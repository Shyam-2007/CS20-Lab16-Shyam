#include "project/graph.h"

#include <algorithm>
#include <queue>
#include <stack>
#include <stdexcept>
#include <unordered_set>
Graph::Graph() = default;

bool Graph::empty() const noexcept {
    return adjacency_.empty();
}

std::size_t Graph::vertexCount() const noexcept {
    return adjacency_.size();
}

std::size_t Graph::edgeCount() const noexcept {
    std::size_t count = 0;
    for (const auto& [vertex, neighbors] : adjacency_) {
        count += neighbors.size();
    }
    return count;
}


bool Graph::addVertex(const Vertex& vertex) {

    return adjacency_.emplace(vertex, std::unordered_map<Vertex, int>{}).second;
}


bool Graph::addEdge(const Vertex& from, const Vertex& to, int weight) {
    addVertex(from);
    addVertex(to);  // 'to' must exist as a vertex even if it has no outgoing edges
    return adjacency_[from].emplace(to, weight).second;
}

// Removes the vertex, its outgoing edges, and every edge pointing INTO it.
bool Graph::removeVertex(const Vertex& vertex) {
    if (adjacency_.erase(vertex) == 0) {
        return false;
    }
    // Incoming edges live in other vertices' maps, so we have to sweep all of them.
    for (auto& [other, neighbors] : adjacency_) {
        neighbors.erase(vertex);
    }
    return true;
}

bool Graph::removeEdge(const Vertex& from, const Vertex& to) {
    auto it = adjacency_.find(from);
    if (it == adjacency_.end()) {
        return false;
    }
    return it->second.erase(to) > 0;
}

// ---------------------------------------------------------------------------
// Queries
// ---------------------------------------------------------------------------

bool Graph::containsVertex(const Vertex& vertex) const {
    return adjacency_.count(vertex) > 0;
}

bool Graph::containsEdge(const Vertex& from, const Vertex& to) const {
    auto it = adjacency_.find(from);
    return it != adjacency_.end() && it->second.count(to) > 0;
}

// Outgoing neighbors, sorted. Empty if the vertex doesn't exist.
std::vector<Graph::Vertex> Graph::neighbors(const Vertex& vertex) const {
    std::vector<Vertex> result;
    auto it = adjacency_.find(vertex);
    if (it == adjacency_.end()) {
        return result;
    }
    result.reserve(it->second.size());
    for (const auto& [to, _] : it->second) {
        result.push_back(to);
    }
    std::sort(result.begin(), result.end());
    return result;
}

int Graph::weight(const Vertex& from, const Vertex& to) const {
    auto it = adjacency_.find(from);
    if (it != adjacency_.end()) {
        auto edge = it->second.find(to);
        if (edge != it->second.end()) {
            return edge->second;
        }
    }
    return 0;
}

// Number of edges pointing INTO vertex. O(V) because we only store outgoing edges.
std::size_t Graph::inDegree(const Vertex& vertex) const {
    std::size_t count = 0;
    for (const auto& [other, neighbors] : adjacency_) {
        count += neighbors.count(vertex);
    }
    return count;
}

// Number of edges leaving vertex. O(1).
std::size_t Graph::outDegree(const Vertex& vertex) const {
    auto it = adjacency_.find(vertex);
    return it == adjacency_.end() ? 0 : it->second.size();
}

std::vector<Graph::Vertex> Graph::vertices() const {
    std::vector<Vertex> result;
    for (const auto& [vertex, _] : adjacency_) {
        result.push_back(vertex);
    }
    std::sort(result.begin(), result.end());
    return result;
}

std::vector<std::pair<Graph::Vertex, Graph::Vertex>> Graph::edges() const {
    std::vector<std::pair<Vertex, Vertex>> result;
    for (const auto& [from, neighbors] : adjacency_) {
        for (const auto& [to, _] : neighbors) {
            result.emplace_back(from, to);
        }
    }
    std::sort(result.begin(), result.end());
    return result;
}

// ---------------------------------------------------------------------------
// Traversals
// ---------------------------------------------------------------------------

// Breadth-first: visit everything 1 edge away, then 2 edges away, etc. Uses a queue.
// A vertex is marked visited when it is ENQUEUED (not dequeued) so it can't be added twice.
std::vector<Graph::Vertex> Graph::bfs(const Vertex& start) const {
    std::vector<Vertex> order;
    if (!containsVertex(start)) {
        return order;
    }

    std::unordered_set<Vertex> visited{start};
    std::queue<Vertex> frontier;
    frontier.push(start);

    while (!frontier.empty()) {
        Vertex current = frontier.front();
        frontier.pop();
        order.push_back(current);

        for (const Vertex& next : neighbors(current)) {
            if (visited.insert(next).second) {  // true only the first time we see 'next'
                frontier.push(next);
            }
        }
    }
    return order;
}

// Depth-first (preorder) from start. The real work is in dfsVisit.
std::vector<Graph::Vertex> Graph::dfs(const Vertex& start) const {
    if (!containsVertex(start)) {
        return {};
    }
    std::unordered_map<Vertex, bool> visited;
    return dfsVisit(start, visited);
}

std::vector<Graph::Vertex> Graph::dfsVisit(const Vertex& vertex,
                                           std::unordered_map<Vertex, bool>& visited) const {
    std::vector<Vertex> order;
    std::stack<Vertex> pending;
    pending.push(vertex);

    while (!pending.empty()) {
        Vertex current = pending.top();
        pending.pop();

        if (visited[current]) {
            continue;  // a vertex can be on the stack more than once; only visit it once
        }
        visited[current] = true;
        order.push_back(current);

        std::vector<Vertex> next = neighbors(current);
        for (auto it = next.rbegin(); it != next.rend(); ++it) {
            if (!visited[*it]) {
                pending.push(*it);
            }
        }
    }
    return order;
}

bool Graph::hasPath(const Vertex& from, const Vertex& to) const {
    if (!containsVertex(from) || !containsVertex(to)) {
        return false;
    }
    // Every vertex reachable from 'from' shows up in its BFS (including 'from' itself).
    std::vector<Vertex> reachable = bfs(from);
    return std::find(reachable.begin(), reachable.end(), to) != reachable.end();
}

std::vector<Graph::Vertex> Graph::shortestPath(const Vertex& from, const Vertex& to) const {
    if (!containsVertex(from) || !containsVertex(to)) {
        return {};
    }

    std::unordered_map<Vertex, int> dist;        
    std::unordered_map<Vertex, Vertex> parent;   
    std::unordered_set<Vertex> done;             

    // Min-heap on (distance, vertex). Ties broken alphabetically by vertex name.
    using Entry = std::pair<int, Vertex>;
    std::priority_queue<Entry, std::vector<Entry>, std::greater<Entry>> pq;

    dist[from] = 0;
    pq.emplace(0, from);

    while (!pq.empty()) {
        auto [d, current] = pq.top();
        pq.pop();

        if (!done.insert(current).second) {
            continue;  // stale entry: we already finalized this vertex with a smaller d
        }
        if (current == to) {
            break;  // the first time 'to' is popped, its distance is final
        }

        for (const auto& [next, w] : adjacency_.at(current)) {
            if (done.count(next)) {
                continue;
            }
            int candidate = d + w;
            auto known = dist.find(next);
            if (known == dist.end() || candidate < known->second) {
                dist[next] = candidate;
                parent[next] = current;
                pq.emplace(candidate, next);
            }
        }
    }

    if (!done.count(to)) {
        return {};  // never reached
    }

    // Walk the parent pointers backwards from 'to', then reverse.
    std::vector<Vertex> path;
    for (Vertex v = to; v != from; v = parent.at(v)) {
        path.push_back(v);
    }
    path.push_back(from);
    std::reverse(path.begin(), path.end());
    return path;
}


std::vector<Graph::Vertex> Graph::topologicalOrder() const {
    std::unordered_set<Vertex> visited;
    std::vector<Vertex> postorder;

    // Recursive helper: a vertex is appended only AFTER all its descendants finish.
    std::function<void(const Vertex&)> visit = [&](const Vertex& v) {
        visited.insert(v);
        for (const Vertex& next : neighbors(v)) {
            if (!visited.count(next)) {
                visit(next);
            }
        }
        postorder.push_back(v);
    };

    for (const Vertex& v : vertices()) {  // sorted, so the result is deterministic
        if (!visited.count(v)) {
            visit(v);
        }
    }

    std::reverse(postorder.begin(), postorder.end());
    return postorder;
}

// Same vertices, every edge flipped: a -> b (weight w) becomes b -> a (weight w).
Graph Graph::transpose() const {
    Graph result;
    for (const auto& [vertex, _] : adjacency_) {
        result.addVertex(vertex);  // keep isolated vertices too
    }
    for (const auto& [from, neighbors] : adjacency_) {
        for (const auto& [to, w] : neighbors) {
            result.adjacency_[to][from] = w;
        }
    }
    return result;
}

std::vector<std::vector<Graph::Vertex>> Graph::stronglyConnectedComponents() const {
    std::vector<std::vector<Vertex>> components;
    Graph reversed = transpose();
    std::unordered_map<Vertex, bool> visited;

    for (const Vertex& v : topologicalOrder()) {
        if (!visited[v]) {
            std::vector<Vertex> component = reversed.dfsVisit(v, visited);
            std::sort(component.begin(), component.end());
            components.push_back(std::move(component));
        }
    }

    std::sort(components.begin(), components.end());
    return components;
}

bool Graph::isStronglyConnected() const {
    if (empty()) {
        return true;
    }
    return stronglyConnectedComponents().size() == 1;
}
