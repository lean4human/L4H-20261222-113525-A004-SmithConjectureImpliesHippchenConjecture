# Smith’s conjecture on longest cycles implies Hippchen’s conjecture on longest paths

## Original statement

If any two longest cycles in every finite simple $k$-connected graph have at least $k$ common vertices for every integer $k\ge 2$, then any two longest paths in every finite simple $k$-connected graph have at least $k$ common vertices for every integer $k\ge 2$.

## Source or original work

Xingzhi Zhan, Intersection of a longest path and a longest cycle in a k-connected graph, arXiv preprint 2612.14683, version 1, December 2026. Section 1, observation of Gutiérrez and Valqui, page 1. The implication is proved by Juan Gutiérrez and Christian Valqui in On two conjectures about the intersection of longest paths and cycles, Section 2, Theorem 3.

## Definitions and assumptions

Graphs are finite and simple. A graph is $k$-connected when it has more than $k$ vertices and deleting any set of fewer than $k$ vertices leaves a connected graph. A detour is a path whose length is maximum among all paths of the graph, and a cummerbund is a cycle whose length is maximum among all cycles of the graph. Common vertices are counted once each.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Intersection of a longest path and a longest cycle in a k-connected graph

https://arxiv.org/pdf/2612.14683v1

File SHA-256: 5fe28b8577a7fba52a5ae5070ace55afef3a0cd71cd6857eb61c60e9961b62af

Section 1, observation of Gutiérrez and Valqui, page 1

It was observed by Gutiérrez and Valqui [2] that Smith’s conjecture implies Hippchen’s conjecture.
