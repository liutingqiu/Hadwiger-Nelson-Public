# Research progress note — 2026-12-06

This note records a research-stage update. It is informational and is not part
of the verified certificate release in this repository.

## What advanced

A separate analytic route aimed at ruling out five-colorings of the Euclidean
plane now has three linked ordinary-mathematics arguments under explicitly
stated measure-theoretic and classical assumptions:

1. A **small-parameter lemma** shows how finitely many nonzero algebraic test
   parameters can be made simultaneously small near zero for the relevant
   rotation-invariant measures with nonnegative Fourier data.
2. A **strict-successor lemma** shows that when a relative square structure is
   not ergodic, it can be enlarged while retaining the route's required
   goodness property.
3. A **terminal-factor lemma** combines chain approximation and maximality to
   obtain an ergodic relative-square factor at the end of that enlargement
   process.

Together these arguments close a substantial structural middle section of the
route. They turn the question “can the needed factor fail to exist?” into the
more specific remaining question of deriving a contradiction from the terminal
factor's radial, Fourier and geometric consequences.

## Evidence level and remaining work

The new material is currently at the level of ordinary mathematical proof
arguments reviewed against their stated hypotheses. It has not yet received a
fresh Lean kernel replay or a full independent rebuild of the external
dependency closure. The downstream radial-mass, Fourier and geometric steps
remain to be completed and independently checked.

This update therefore does **not** establish any of the following:

- `chi(R^2) >= 6`, `chi(R^2) = 6`, or the exact Hadwiger–Nelson answer;
- a finite unit-distance graph that is proved not six-colorable;
- a standard-real-plane Lean formalization of the new route;
- a new result about the off-diagonal parameter `d = 1`.

The verified release in this repository remains the separately checkable
off-diagonal certificate collection. Its Lean interval theorem still uses the
custom `ArchOrderedField` interface and does not instantiate the ordinary
real plane.

## 中文说明

这次进展属于**实质性的证明链进展**，但还不是 Hadwiger–Nelson 问题的完成答案。
可以把它理解为：先证明一批关键参数能同时压到足够小；再证明如果当前结构还不够
规整，就能继续扩大；最后证明扩大到不能再扩大时，会得到一种很强的“终端结构”，
其相对平方必须具有遍历性。

这样补上了整条路线中间很难的一段抽象台阶。剩下还要把这个终端结构继续送入径向
质量、Fourier 分析和几何部分，最终得到矛盾。当前材料是普通数学论证，尚未完成新的
Lean 内核重放，也没有证明平面色数已经达到 6，更没有求出准确色数。
