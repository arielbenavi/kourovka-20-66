module

public import Mathlib

@[expose] public section

/-!
# Kourovka Notebook, Problem 20.66 (V. I. Murashka, A. F. Vasil'ev)

A *Schmidt `(p, q)`-group* is a finite non-nilpotent group all of whose proper subgroups are
nilpotent and whose Sylow `p`-subgroup is normal. The *`N`-critical graph* of a finite group `G`
has the prime divisors of `|G|` as vertices, and `(p, q)` is an edge if and only if `G` has a
Schmidt `(p, q)`-subgroup. Suppose that `G = AB = AC = BC` for subgroups `A`, `B`, `C` of `G`.
Is the `N`-critical graph of `G` the union of the `N`-critical graphs of `A`, `B` and `C`?

The theorem below says that the answer is no.
-/

namespace Kourovka2066


/-- A Schmidt `(p, q)`-group: a finite non-nilpotent group all of whose proper subgroups are
nilpotent, whose order is divisible exactly by the primes `p ≠ q`, and whose Sylow `p`-subgroup
is normal. -/
def IsSchmidt (p q : ℕ) (G : Type*) [Group G] : Prop :=
  Finite G ∧ ¬ Group.IsNilpotent G ∧ (∀ H : Subgroup G, H ≠ ⊤ → Group.IsNilpotent H) ∧
    (Nat.card G).primeFactors = {p, q} ∧ p ≠ q ∧ ∀ P : Sylow p G, (P : Subgroup G).Normal

/-- `(p, q)` is an edge of the `N`-critical graph of `G`: `G` has a Schmidt `(p, q)`-subgroup. -/
def HasEdge (G : Type*) [Group G] (p q : ℕ) : Prop :=
  ∃ S : Subgroup G, IsSchmidt p q S


open scoped Pointwise

/-- **Kourovka Notebook, Problem 20.66 has a negative answer.** There is a finite group `G` with
subgroups `A`, `B`, `C` such that `G = AB = AC = BC`, and an edge of the `N`-critical graph of `G`
that is not an edge of the `N`-critical graph of `A`, `B` or `C`. -/
theorem kourovka_20_66 :
    ¬ ∀ (Γ : Type) [Group Γ] [Finite Γ] (A B C : Subgroup Γ),
      (A : Set Γ) * (B : Set Γ) = Set.univ → (A : Set Γ) * (C : Set Γ) = Set.univ →
      (B : Set Γ) * (C : Set Γ) = Set.univ →
      ∀ p q : ℕ, HasEdge Γ p q ↔ HasEdge A p q ∨ HasEdge B p q ∨ HasEdge C p q := by
  sorry

end Kourovka2066
