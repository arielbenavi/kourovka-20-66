module

public import Mathlib

@[expose] public section

/-!
# Kourovka Notebook, Problem 20.66 (V. I. Murashka, A. F. Vasil'ev): a negative answer

A *Schmidt `(p, q)`-group* is a finite non-nilpotent group all of whose proper subgroups are
nilpotent and whose Sylow `p`-subgroup is normal. The *`N`-critical graph* of a finite group `G`
has the prime divisors of `|G|` as vertices, and `(p, q)` is an edge if and only if `G` has a
Schmidt `(p, q)`-subgroup. Problem 20.66 asks: if `G = AB = AC = BC` for subgroups `A`, `B`, `C`,
is the `N`-critical graph of `G` the union of the `N`-critical graphs of `A`, `B` and `C`?

The answer is no. The Notebook attributes the counterexample to B. G. Di Siena (ProofForum
PF:2026.000034, November 2026): `G = AGL(3, 2)` of order 1344, `A` the translation subgroup `F₂³`,
`B = GL(3, 2)` the stabiliser of `0`, and `C ≅ PSL(2, 7)` acting on the 8 points as on the
projective line over `F₇`. The edge `(2, 7)` comes from `F₂³ ⋊ C₇ ≤ G` and is missing in
`A`, `B` and `C`. This file is a formal proof of that counterexample, by a different route.

Model: `G` is the group of permutations `σ` of `Fin 8` with `σ (x + y + z) = σ x + σ y + σ z`,
where `+` is bitwise xor. `C` is the subgroup of `G` that preserves harmonic conjugates on the
projective line. The proof uses no fact about `PSL(2, 7)` or `GL(3, 2)` beyond element counts
obtained from explicit injections, and two abstract lemmas:

* `isSchmidt_of_card_56`: a group of order 56 with a normal subgroup of order 8 and a
  non-central element of order 7 is a Schmidt `(2, 7)`-group;
* `not_hasEdge_of_card_dvd_168`: a group whose order divides 168 and which has two elements
  `h₁`, `h₂` with `h₁ ^ 7 = h₂ ^ 7 = 1` and `h₁ * h₂` of order 3 has no Schmidt
  `(2, 7)`-subgroup.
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

section General

variable {K : Type*} [Group K] [Finite K]

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

omit [Finite K] in
/-- A Sylow `p`-subgroup is normal if `p` does not divide the order of the group. -/
lemma sylow_normal_of_not_dvd {p : ℕ} [Fact p.Prime] (h : ¬ p ∣ Nat.card K) (P : Sylow p K) :
    (P : Subgroup K).Normal := by
  have h1 : Nat.card (P : Subgroup K) = 1 := by
    rcases P.isPGroup.card_eq_or_dvd with h1 | h1
    · exact h1
    · exact absurd (h1.trans (Subgroup.card_subgroup_dvd_card _)) h
  have : (P : Subgroup K) = ⊥ := Subgroup.eq_bot_of_card_eq _ h1
  rw [this]; infer_instance

/-- A group whose order divides 28 and whose Sylow 2-subgroups are normal is nilpotent. -/
lemma nilpotent_of_card_dvd_28 (hc : Nat.card K ∣ 28)
    (h2 : ∀ P : Sylow 2 K, (P : Subgroup K).Normal) : Group.IsNilpotent K := by
  refine (Group.isNilpotent_of_finite_tfae.out 1 4 rfl rfl).mpr ?_
  intro p hp P
  by_cases hp2 : p = 2
  · subst hp2; exact h2 P
  by_cases hp7 : p = 7
  · subst hp7
    have hidx : (P : Subgroup K).index ∣ 4 := by
      have h1 : (P : Subgroup K).index ∣ 4 * 7 := (Subgroup.index_dvd_card _).trans hc
      have h2 : Nat.Coprime (P : Subgroup K).index 7 :=
        (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr P.not_dvd_index))
      exact h2.dvd_of_dvd_mul_right h1
    have hdvd : Nat.card (Sylow 7 K) ∣ 4 := (Sylow.card_dvd_index P).trans hidx
    have hmod : Nat.card (Sylow 7 K) ≡ 1 [MOD 7] := card_sylow_modEq_one 7 K
    have hle : Nat.card (Sylow 7 K) ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
    have hone : Nat.card (Sylow 7 K) = 1 := by
      unfold Nat.ModEq at hmod
      omega
    have : Subsingleton (Sylow 7 K) := (Nat.card_eq_one_iff_unique.mp hone).1
    exact Sylow.normal_of_subsingleton P
  · have hnd : ¬ p ∣ Nat.card K := by
      intro h
      have h28 : p ∣ 28 := h.trans hc
      have hpp := hp.out
      have h28' : p ∣ 2 ^ 2 * 7 := h28
      rcases (Nat.Prime.dvd_mul hpp).mp h28' with h | h
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp (hpp.dvd_of_dvd_pow h))
      · exact hp7 ((Nat.prime_dvd_prime_iff_eq hpp (by norm_num)).mp h)
    exact sylow_normal_of_not_dvd hnd P

/-- A normal `2`-subgroup `N` whose index is odd-prime-like (`N.index ∣ 7`) is the unique Sylow
`2`-subgroup. -/
lemma sylow2_eq_of_normal (N : Subgroup K) [N.Normal] (hN : IsPGroup 2 N) (hi : N.index ∣ 7)
    (P : Sylow 2 K) : (P : Subgroup K) = N := by
  have hsup : IsPGroup 2 (N ⊔ (P : Subgroup K) : Subgroup K) := hN.to_sup_of_normal_left P.isPGroup
  have hle : N ≤ (P : Subgroup K) := by
    have := P.maximal_isPGroup.2 hsup le_sup_right
    exact le_trans le_sup_left this
  symm
  refine Subgroup.eq_of_le_of_card_ge hle ?_
  -- card P is a power of 2 dividing card N * index N, index N ∣ 7
  have h1 : Nat.card (P : Subgroup K) ∣ Nat.card N * N.index := by
    rw [Subgroup.card_mul_index]; exact Subgroup.card_subgroup_dvd_card _
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card.mp P.isPGroup)
  have hcop : Nat.Coprime (Nat.card (P : Subgroup K)) N.index := by
    rw [hk]
    exact Nat.Coprime.coprime_dvd_right hi (Nat.Coprime.pow_left k (by norm_num))
  exact Nat.le_of_dvd Nat.card_pos (hcop.dvd_of_dvd_mul_right h1)

/-- **Schmidt groups of order 56.** A group of order `56` with a normal subgroup `N` of order `8`
and an element of order `7` that does not centralise `N` is a Schmidt `(2, 7)`-group. -/
lemma isSchmidt_of_card_56 (hc : Nat.card K = 56) (N : Subgroup K) [N.Normal]
    (hN : Nat.card N = 8) (g n : K) (hg : g ^ 7 = 1) (hn : n ∈ N) (hgn : g * n ≠ n * g) :
    IsSchmidt 2 7 K := by
  have hN2 : IsPGroup 2 N := IsPGroup.of_card (n := 3) (by rw [hN]; norm_num)
  have hNi : N.index = 7 := by
    have := Subgroup.card_mul_index N
    rw [hN, hc] at this; omega
  refine ⟨inferInstance, ?_, ?_, ?_, by norm_num, ?_⟩
  · -- not nilpotent
    intro hnil
    have hg7 : IsPGroup 7 (Subgroup.zpowers g) := by
      by_cases h1 : g = 1
      · exact IsPGroup.of_card (n := 0) (by rw [Nat.card_zpowers]; simp [h1])
      · exact IsPGroup.of_card (n := 1) (by
          rw [Nat.card_zpowers]; simpa using orderOf_eq_prime hg h1)
    obtain ⟨Q, hQ⟩ := hg7.exists_le_sylow
    have hQn : (Q : Subgroup K).Normal :=
      (Group.isNilpotent_of_finite_tfae.out 1 4 rfl rfl).mp hnil 7 inferInstance Q
    have hdisj : Disjoint N (Q : Subgroup K) :=
      IsPGroup.disjoint_of_ne 2 7 (by norm_num) _ _ hN2 Q.isPGroup
    have := Subgroup.commute_of_normal_of_disjoint N Q inferInstance hQn hdisj n g hn
      (hQ (Subgroup.mem_zpowers g))
    exact hgn this.eq.symm
  · -- proper subgroups are nilpotent
    intro H hH
    have hdvd : Nat.card H ∣ 56 := hc ▸ Subgroup.card_subgroup_dvd_card H
    have hne : Nat.card H ≠ 56 := fun h => hH (Subgroup.eq_top_of_card_eq H (h.trans hc.symm))
    have hle : Nat.card H ≤ 56 := Nat.le_of_dvd (by norm_num) hdvd
    by_cases h8 : Nat.card H = 8
    · have : IsPGroup 2 H := IsPGroup.of_card (n := 3) (by rw [h8]; norm_num)
      exact this.isNilpotent
    have h28 : Nat.card H ∣ 28 := by
      generalize Nat.card H = m at *
      interval_cases m <;> simp_all
    refine nilpotent_of_card_dvd_28 h28 fun P => ?_
    have hi : (N.subgroupOf H).index ∣ 7 := by
      have := Subgroup.relIndex_dvd_index_of_normal N H
      rwa [hNi] at this
    rw [sylow2_eq_of_normal (N.subgroupOf H) (hN2.comap_subtype) hi P]
    infer_instance
  · rw [hc]
    have : (56 : ℕ) = 2 ^ 3 * 7 := by norm_num
    rw [this, Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_prime_pow
      (by norm_num) (by norm_num), Nat.Prime.primeFactors (by norm_num)]
    rfl
  · intro P
    rw [sylow2_eq_of_normal N hN2 (by rw [hNi]) P]
    infer_instance

/-- **No Schmidt `(2, 7)`-subgroup.** Let `X` be a group whose order divides `168`, with two
elements `h₁`, `h₂` such that `h₁ ^ 7 = h₂ ^ 7 = 1` and `h₁ * h₂` has order `3`. Then `X` has no
Schmidt `(2, 7)`-subgroup. -/
lemma not_hasEdge_of_card_dvd_168 (hc : Nat.card K ∣ 168) (h₁ h₂ : K) (h17 : h₁ ^ 7 = 1)
    (h27 : h₂ ^ 7 = 1) (h3 : orderOf (h₁ * h₂) = 3) : ¬ HasEdge K 2 7 := by
  rintro ⟨S, -, hnn, -, hpf, -, hsyl⟩
  have hdvd : Nat.card S ∣ 168 := (Subgroup.card_subgroup_dvd_card S).trans hc
  have hpos : Nat.card S ≠ 0 := Nat.card_pos.ne'
  have h2 : 2 ∣ Nat.card S := Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp)
  have h7 : 7 ∣ Nat.card S := Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp)
  have hn3 : ¬ 3 ∣ Nat.card S := fun h => by
    have : 3 ∈ (Nat.card S).primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h, hpos⟩
    rw [hpf] at this; simp at this
  have hle : Nat.card S ≤ 168 := Nat.le_of_dvd (by norm_num) hdvd
  have hcases : Nat.card S ∣ 28 ∨ Nat.card S = 56 := by
    generalize Nat.card S = m at *
    interval_cases m <;> simp_all
  rcases hcases with h28 | h56
  · exact hnn (nilpotent_of_card_dvd_28 h28 hsyl)
  · -- index of S in K is at most 3, so elements of order 7 lie in S
    have hidx : S.index ≤ 3 := by
      have h1 := Subgroup.card_mul_index S
      rw [h56] at h1
      have h2 : 56 * S.index ≤ 168 := h1 ▸ Nat.le_of_dvd (by norm_num) hc
      omega
    have key : ∀ x : K, x ^ 7 = 1 → x ∈ S := by
      intro x hx
      let φ := MulAction.toPermHom K (K ⧸ S)
      have h1 : orderOf (φ x) ∣ 7 := orderOf_dvd_of_pow_eq_one (by rw [← map_pow, hx, map_one])
      have h2 : orderOf (φ x) ∣ (Nat.card (K ⧸ S)).factorial := by
        rw [← Nat.card_perm]; exact orderOf_dvd_natCard _
      have h3 : (Nat.card (K ⧸ S)).factorial ∣ 6 := by
        have : Nat.card (K ⧸ S) = S.index := rfl
        rw [this]
        exact (Nat.factorial_dvd_factorial hidx)
      have h4 : orderOf (φ x) = 1 := by
        have h5 : orderOf (φ x) ∣ Nat.gcd 7 6 := Nat.dvd_gcd h1 (h2.trans h3)
        simpa using h5
      have h5 : φ x = 1 := orderOf_eq_one_iff.mp h4
      have h6 : x • ((1 : K) : K ⧸ S) = ((1 : K) : K ⧸ S) := by
        have := congrArg (fun σ => σ ((1 : K) : K ⧸ S)) h5
        simpa [φ] using this
      rw [MulAction.Quotient.smul_mk, QuotientGroup.eq] at h6
      simpa using S.inv_mem h6
    have hmem : h₁ * h₂ ∈ S := S.mul_mem (key _ h17) (key _ h27)
    have := S.orderOf_dvd_natCard hmem
    rw [h3, h56] at this
    omega

end General


/-! ## The concrete group: affine permutations of `F₂³ = Fin 8` -/

section Concrete

open Equiv
open scoped Pointwise

/-- The permutations of `Fin 8` that commute with a ternary operation `f`. -/
def Pres (f : Fin 8 → Fin 8 → Fin 8 → Fin 8) : Subgroup (Perm (Fin 8)) where
  carrier := {σ | ∀ a b c, σ (f a b c) = f (σ a) (σ b) (σ c)}
  one_mem' := fun _ _ _ => rfl
  mul_mem' := by
    intro σ τ hσ hτ a b c
    simp only [Perm.coe_mul, Function.comp_apply]
    rw [hτ, hσ]
  inv_mem' := by
    intro σ hσ a b c
    apply σ.injective
    rw [hσ]
    simp

lemma mem_Pres {f : Fin 8 → Fin 8 → Fin 8 → Fin 8} {σ : Perm (Fin 8)} :
    σ ∈ Pres f ↔ ∀ a b c, σ (f a b c) = f (σ a) (σ b) (σ c) := Iff.rfl

/-- `Fin 8` is `F₂³` (binary digits), `^^^` is vector addition, and this is `a + b + c`. -/
def add3 (a b c : Fin 8) : Fin 8 := a ^^^ b ^^^ c

/-- Identify `Fin 8` with the projective line over `F₇` by
`0, 1, 2, 3, 4, 5, 6, ∞ ↦ 0, 1, 2, 4, 3, 7, 5, 6`. For distinct `a, b, c`, `harm a b c` is the
point `d` with cross-ratio `(a, b; c, d) = -1`. If `a, b, c` are not distinct, it is `a`. -/
def harm : Fin 8 → Fin 8 → Fin 8 → Fin 8 :=
  ![![![0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 4, 6, 2, 7, 3, 5],
      ![0, 6, 0, 5, 7, 3, 1, 4],
      ![0, 7, 6, 0, 5, 4, 2, 1],
      ![0, 3, 5, 1, 0, 2, 7, 6],
      ![0, 2, 1, 7, 6, 0, 4, 3],
      ![0, 5, 7, 4, 3, 1, 0, 2],
      ![0, 4, 3, 2, 1, 6, 5, 0]],
    ![![1, 1, 4, 6, 2, 7, 3, 5],
      ![1, 1, 1, 1, 1, 1, 1, 1],
      ![5, 1, 1, 4, 3, 0, 7, 6],
      ![4, 1, 7, 1, 0, 6, 5, 2],
      ![7, 1, 6, 5, 1, 3, 2, 0],
      ![6, 1, 3, 2, 7, 1, 0, 4],
      ![2, 1, 0, 7, 5, 4, 1, 3],
      ![3, 1, 5, 0, 6, 2, 4, 1]],
    ![![2, 6, 2, 5, 7, 3, 1, 4],
      ![5, 2, 2, 4, 3, 0, 7, 6],
      ![2, 2, 2, 2, 2, 2, 2, 2],
      ![7, 5, 2, 2, 6, 1, 4, 0],
      ![1, 0, 2, 7, 2, 6, 5, 3],
      ![4, 7, 2, 6, 0, 2, 3, 1],
      ![3, 4, 2, 0, 1, 7, 2, 5],
      ![6, 3, 2, 1, 5, 4, 0, 2]],
    ![![3, 7, 6, 3, 5, 4, 2, 1],
      ![4, 3, 7, 3, 0, 6, 5, 2],
      ![7, 5, 3, 3, 6, 1, 4, 0],
      ![3, 3, 3, 3, 3, 3, 3, 3],
      ![6, 2, 1, 3, 3, 7, 0, 5],
      ![2, 4, 0, 3, 1, 3, 7, 6],
      ![1, 0, 5, 3, 7, 2, 3, 4],
      ![5, 6, 4, 3, 2, 0, 1, 3]],
    ![![4, 3, 5, 1, 4, 2, 7, 6],
      ![7, 4, 6, 5, 4, 3, 2, 0],
      ![1, 0, 4, 7, 4, 6, 5, 3],
      ![6, 2, 1, 4, 4, 7, 0, 5],
      ![4, 4, 4, 4, 4, 4, 4, 4],
      ![3, 6, 7, 0, 4, 4, 1, 2],
      ![5, 7, 3, 2, 4, 0, 4, 1],
      ![2, 5, 0, 6, 4, 1, 3, 4]],
    ![![5, 2, 1, 7, 6, 5, 4, 3],
      ![6, 5, 3, 2, 7, 5, 0, 4],
      ![4, 7, 5, 6, 0, 5, 3, 1],
      ![2, 4, 0, 5, 1, 5, 7, 6],
      ![3, 6, 7, 0, 5, 5, 1, 2],
      ![5, 5, 5, 5, 5, 5, 5, 5],
      ![7, 3, 4, 1, 2, 5, 5, 0],
      ![1, 0, 6, 4, 3, 5, 2, 5]],
    ![![6, 5, 7, 4, 3, 1, 6, 2],
      ![2, 6, 0, 7, 5, 4, 6, 3],
      ![3, 4, 6, 0, 1, 7, 6, 5],
      ![1, 0, 5, 6, 7, 2, 6, 4],
      ![5, 7, 3, 2, 6, 0, 6, 1],
      ![7, 3, 4, 1, 2, 6, 6, 0],
      ![6, 6, 6, 6, 6, 6, 6, 6],
      ![4, 2, 1, 5, 0, 3, 6, 6]],
    ![![7, 4, 3, 2, 1, 6, 5, 7],
      ![3, 7, 5, 0, 6, 2, 4, 7],
      ![6, 3, 7, 1, 5, 4, 0, 7],
      ![5, 6, 4, 7, 2, 0, 1, 7],
      ![2, 5, 0, 6, 7, 1, 3, 7],
      ![1, 0, 6, 4, 3, 7, 2, 7],
      ![4, 2, 1, 5, 0, 3, 7, 7],
      ![7, 7, 7, 7, 7, 7, 7, 7]]]

/-- `AGL(3, 2)`: the affine permutations of `F₂³`. -/
def G : Subgroup (Perm (Fin 8)) := Pres add3

/-- The permutations that preserve harmonic conjugates: `PGL(2, 7)`. -/
def T : Subgroup (Perm (Fin 8)) := Pres harm

/-- Translation by `a`. -/
def tr (a : Fin 8) : Perm (Fin 8) :=
  ⟨fun x => x ^^^ a, fun x => x ^^^ a, by intro x; revert x a; decide, by intro x; revert x a; decide⟩

@[simp] lemma tr_apply (a x : Fin 8) : tr a x = x ^^^ a := rfl

lemma tr_mul (a b : Fin 8) : tr a * tr b = tr (a ^^^ b) := by
  ext x; simp only [Perm.coe_mul, Function.comp_apply, tr_apply]; revert x a b; decide

lemma tr_zero : tr 0 = 1 := by
  ext x; simp only [tr_apply, Perm.coe_one, id_eq]; revert x; decide

lemma tr_inv (a : Fin 8) : (tr a)⁻¹ = tr a := by
  rw [inv_eq_iff_mul_eq_one, tr_mul]
  have : a ^^^ a = 0 := by revert a; decide
  rw [this, tr_zero]

/-- The translation subgroup `A = F₂³`. -/
def A : Subgroup (Perm (Fin 8)) where
  carrier := Set.range tr
  one_mem' := ⟨0, tr_zero⟩
  mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, (tr_mul a b).symm⟩
  inv_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨a, (tr_inv a).symm⟩

/-- The stabiliser of `0` in `G`: `B = GL(3, 2)`. -/
def B : Subgroup (Perm (Fin 8)) := G ⊓ MulAction.stabilizer (Perm (Fin 8)) (0 : Fin 8)

/-- `C = PSL(2, 7)`, acting on the projective line over `F₇`. -/
def C : Subgroup (Perm (Fin 8)) := G ⊓ T

def h₁ : Perm (Fin 8) := ⟨![0, 2, 4, 6, 3, 1, 7, 5], ![0, 5, 1, 4, 2, 7, 3, 6], by decide, by decide⟩
def h₂ : Perm (Fin 8) := ⟨![0, 2, 5, 7, 1, 3, 4, 6], ![0, 4, 1, 5, 6, 2, 7, 3], by decide, by decide⟩
def c₁ : Perm (Fin 8) := ⟨![1, 2, 4, 7, 3, 0, 6, 5], ![5, 0, 1, 4, 2, 7, 6, 3], by decide, by decide⟩
def c₂ : Perm (Fin 8) := ⟨![1, 4, 6, 3, 2, 7, 5, 0], ![7, 0, 4, 3, 1, 6, 2, 5], by decide, by decide⟩

lemma h₁_mem_G : h₁ ∈ G := by rw [G, mem_Pres]; decide
lemma h₂_mem_G : h₂ ∈ G := by rw [G, mem_Pres]; decide
lemma c₁_mem_G : c₁ ∈ G := by rw [G, mem_Pres]; decide
lemma c₂_mem_G : c₂ ∈ G := by rw [G, mem_Pres]; decide
lemma c₁_mem_T : c₁ ∈ T := by rw [T, mem_Pres]; decide
lemma c₂_mem_T : c₂ ∈ T := by rw [T, mem_Pres]; decide

lemma h₁_pow : h₁ ^ 7 = 1 := by decide
lemma h₂_pow : h₂ ^ 7 = 1 := by decide
lemma h₁₂_pow : (h₁ * h₂) ^ 3 = 1 := by decide
lemma h₁₂_ne : h₁ * h₂ ≠ 1 := by decide
lemma c₁_pow : c₁ ^ 7 = 1 := by decide
lemma c₂_pow : c₂ ^ 7 = 1 := by decide
lemma c₁₂_pow : (c₁ * c₂) ^ 3 = 1 := by decide
lemma c₁₂_ne : c₁ * c₂ ≠ 1 := by decide

/-! ### Elementary facts on `^^^` -/

lemma xor_zero' (x : Fin 8) : x ^^^ 0 = x := by revert x; decide
lemma zero_xor' (x : Fin 8) : 0 ^^^ x = x := by revert x; decide
lemma xor_assoc' (x y z : Fin 8) : x ^^^ y ^^^ z = x ^^^ (y ^^^ z) := by revert x y z; decide

lemma apply_xor {σ : Perm (Fin 8)} (hσ : σ ∈ G) (h0 : σ 0 = 0) (x y : Fin 8) :
    σ (x ^^^ y) = σ x ^^^ σ y := by
  have := hσ x y 0
  simpa [add3, xor_zero', h0] using this

/-! ### The translation subgroup -/

lemma A_le_G : A ≤ G := by
  rintro _ ⟨a, rfl⟩
  rw [G, mem_Pres]
  simp only [tr_apply, add3]
  revert a; decide

lemma card_A : Nat.card A = 8 := by
  have e : Fin 8 ≃ A := Equiv.ofBijective (fun a => ⟨tr a, a, rfl⟩) ⟨by
    intro a b h
    have := congrArg (fun σ : A => (σ : Perm (Fin 8)) 0) h
    simpa [zero_xor'] using this, by
    rintro ⟨_, a, rfl⟩; exact ⟨a, rfl⟩⟩
  rw [← Nat.card_congr e]; simp

lemma conj_tr {g : Perm (Fin 8)} (hg : g ∈ G) (a : Fin 8) :
    g * tr a * g⁻¹ = tr (g a ^^^ g 0) := by
  ext x
  simp only [Perm.coe_mul, Function.comp_apply, tr_apply]
  have := hg (g⁻¹ x) a 0
  simp only [add3, xor_zero'] at this
  rw [this, xor_assoc']
  simp

instance A_normal : (A.subgroupOf G).Normal := by
  refine ⟨fun n hn g => ?_⟩
  rw [Subgroup.mem_subgroupOf] at hn ⊢
  obtain ⟨a, ha⟩ := hn
  refine ⟨g.1 a ^^^ g.1 0, ?_⟩
  simp only [Subgroup.coe_mul, InvMemClass.coe_inv, ← ha]
  exact (conj_tr g.2 a).symm

/-! ### `B = GL(3, 2)` has at most 168 elements -/

lemma mem_B {σ : Perm (Fin 8)} : σ ∈ B ↔ σ ∈ G ∧ σ 0 = 0 := by
  simp [B, Subgroup.mem_inf, MulAction.mem_stabilizer_iff]

/-- Ordered bases of `F₂³`. -/
def TB : Finset (Fin 8 × Fin 8 × Fin 8) :=
  Finset.univ.filter fun t => t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.1 ≠ t.2.1 ∧ t.2.2 ≠ 0 ∧ t.2.2 ≠ t.1 ∧
    t.2.2 ≠ t.2.1 ∧ t.2.2 ≠ t.1 ^^^ t.2.1

lemma card_TB : TB.card = 168 := by decide +kernel

lemma card_B_le : Nat.card B ≤ 168 := by
  have hf : ∀ σ : B, ((σ : Perm (Fin 8)) 1, (σ : Perm (Fin 8)) 2, (σ : Perm (Fin 8)) 4) ∈ TB := by
    rintro ⟨σ, hσ⟩
    obtain ⟨hG, h0⟩ := mem_B.mp hσ
    have h3 : σ 3 = σ 1 ^^^ σ 2 := apply_xor hG h0 1 2
    have inj : ∀ x y : Fin 8, x ≠ y → σ x ≠ σ y := fun x y h h' => h (σ.injective h')
    simp only [TB, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← h0]; exact inj _ _ (by decide)
    · rw [← h0]; exact inj _ _ (by decide)
    · exact inj _ _ (by decide)
    · rw [← h0]; exact inj _ _ (by decide)
    · exact inj _ _ (by decide)
    · exact inj _ _ (by decide)
    · rw [← h3]; exact inj _ _ (by decide)
  let f : B → TB := fun σ => ⟨_, hf σ⟩
  have finj : Function.Injective f := by
    rintro ⟨σ, hσ⟩ ⟨τ, hτ⟩ h
    obtain ⟨hG, h0⟩ := mem_B.mp hσ
    obtain ⟨hG', h0'⟩ := mem_B.mp hτ
    have h' := congrArg Subtype.val h
    simp only [f, Prod.mk.injEq] at h'
    obtain ⟨e1, e2, e4⟩ := h'
    have key : ∀ x : Fin 8, σ x = τ x := by
      intro x
      have x3 : σ 3 = τ 3 := by
        rw [show (3 : Fin 8) = 1 ^^^ 2 by decide, apply_xor hG h0, apply_xor hG' h0', e1, e2]
      have x5 : σ 5 = τ 5 := by
        rw [show (5 : Fin 8) = 1 ^^^ 4 by decide, apply_xor hG h0, apply_xor hG' h0', e1, e4]
      have x6 : σ 6 = τ 6 := by
        rw [show (6 : Fin 8) = 2 ^^^ 4 by decide, apply_xor hG h0, apply_xor hG' h0', e2, e4]
      have x7 : σ 7 = τ 7 := by
        rw [show (7 : Fin 8) = 3 ^^^ 4 by decide, apply_xor hG h0, apply_xor hG' h0', x3, e4]
      fin_cases x
      · exact h0.trans h0'.symm
      · exact e1
      · exact e2
      · exact x3
      · exact e4
      · exact x5
      · exact x6
      · exact x7
    exact Subtype.ext (Equiv.ext key)
  have := Nat.card_le_card_of_injective f finj
  simpa [card_TB] using this

/-! ### `C = PSL(2, 7)` has exactly 168 elements -/

lemma mem_C {σ : Perm (Fin 8)} : σ ∈ C ↔ σ ∈ G ∧ σ ∈ T := Subgroup.mem_inf

/-- The possible images of `(0, 1, 2)` under an element of `C`. -/
def TC : Finset (Fin 8 × Fin 8 × Fin 8) :=
  Finset.univ.filter fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
    harm t.1 t.2.2 (harm t.1 t.2.1 t.2.2) = t.2.1 ^^^ t.2.2 ^^^ harm t.1 t.2.1 t.2.2

lemma card_TC : TC.card = 168 := by decide +kernel

lemma card_C_le : Nat.card C ≤ 168 := by
  have e4 : ∀ σ ∈ T, σ 4 = harm (σ 0) (σ 1) (σ 2) := fun σ h => h 0 1 2
  have e6 : ∀ σ ∈ T, σ 6 = harm (σ 0) (σ 2) (σ 1) := fun σ h => h 0 2 1
  have e3 : ∀ σ ∈ T, σ 3 = harm (σ 0) (σ 1) (σ 6) := fun σ h => h 0 1 6
  have e7 : ∀ σ ∈ T, σ 7 = harm (σ 0) (σ 2) (σ 4) := fun σ h => h 0 2 4
  have e5 : ∀ σ ∈ T, σ 5 = harm (σ 0) (σ 1) (σ 7) := fun σ h => h 0 1 7
  have hf : ∀ σ : C, ((σ : Perm (Fin 8)) 0, (σ : Perm (Fin 8)) 1, (σ : Perm (Fin 8)) 2) ∈ TC := by
    rintro ⟨σ, hσ⟩
    obtain ⟨hG, hT⟩ := mem_C.mp hσ
    have inj : ∀ x y : Fin 8, x ≠ y → σ x ≠ σ y := fun x y h h' => h (σ.injective h')
    simp only [TC, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨inj _ _ (by decide), inj _ _ (by decide), inj _ _ (by decide), ?_⟩
    have h7 : σ 7 = σ 1 ^^^ σ 2 ^^^ σ 4 := hG 1 2 4
    rw [← e4 σ hT, ← e7 σ hT, h7]
  let f : C → TC := fun σ => ⟨_, hf σ⟩
  have finj : Function.Injective f := by
    rintro ⟨σ, hσ⟩ ⟨τ, hτ⟩ h
    obtain ⟨-, hT⟩ := mem_C.mp hσ
    obtain ⟨-, hT'⟩ := mem_C.mp hτ
    have h' := congrArg Subtype.val h
    simp only [f, Prod.mk.injEq] at h'
    obtain ⟨x0, x1, x2⟩ := h'
    have x4 : σ 4 = τ 4 := by rw [e4 σ hT, e4 τ hT', x0, x1, x2]
    have x6 : σ 6 = τ 6 := by rw [e6 σ hT, e6 τ hT', x0, x1, x2]
    have x3 : σ 3 = τ 3 := by rw [e3 σ hT, e3 τ hT', x0, x1, x6]
    have x7 : σ 7 = τ 7 := by rw [e7 σ hT, e7 τ hT', x0, x2, x4]
    have x5 : σ 5 = τ 5 := by rw [e5 σ hT, e5 τ hT', x0, x1, x7]
    have key : ∀ x : Fin 8, σ x = τ x := by
      intro x
      fin_cases x
      · exact x0
      · exact x1
      · exact x2
      · exact x3
      · exact x4
      · exact x5
      · exact x6
      · exact x7
    exact Subtype.ext (Equiv.ext key)
  have := Nat.card_le_card_of_injective f finj
  simpa [card_TC] using this

lemma c₁_mem_C : c₁ ∈ C := mem_C.mpr ⟨c₁_mem_G, c₁_mem_T⟩
lemma c₂_mem_C : c₂ ∈ C := mem_C.mpr ⟨c₂_mem_G, c₂_mem_T⟩

/-- `C` is transitive on the 8 points. -/
lemma C_transitive (x : Fin 8) : ∃ c ∈ C, c 0 = x := by
  fin_cases x
  · exact ⟨1, C.one_mem, rfl⟩
  · exact ⟨c₁, c₁_mem_C, by decide⟩
  · exact ⟨c₁ ^ 2, C.pow_mem c₁_mem_C 2, by decide⟩
  · exact ⟨c₁ ^ 4, C.pow_mem c₁_mem_C 4, by decide⟩
  · exact ⟨c₁ ^ 3, C.pow_mem c₁_mem_C 3, by decide⟩
  · exact ⟨c₁ ^ 6, C.pow_mem c₁_mem_C 6, by decide⟩
  · exact ⟨c₂ ^ 4, C.pow_mem c₂_mem_C 4, by decide⟩
  · exact ⟨c₁ ^ 5, C.pow_mem c₁_mem_C 5, by decide⟩

lemma card_C : Nat.card C = 168 := by
  have h7 : 7 ∣ Nat.card C := by
    have h : orderOf (⟨c₁, c₁_mem_C⟩ : C) = 7 :=
      orderOf_eq_prime (Subtype.ext c₁_pow) (fun h => by
        have := congrArg Subtype.val h; revert this; decide)
    exact h ▸ orderOf_dvd_natCard _
  have h3 : 3 ∣ Nat.card C := by
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have h : orderOf (⟨c₁ * c₂, C.mul_mem c₁_mem_C c₂_mem_C⟩ : C) = 3 :=
      orderOf_eq_prime (Subtype.ext c₁₂_pow) (fun h => c₁₂_ne (congrArg Subtype.val h))
    exact h ▸ orderOf_dvd_natCard _
  have h8 : 8 ∣ Nat.card C := by
    have horb : MulAction.orbit C (0 : Fin 8) = Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true]
      obtain ⟨c, hc, hx⟩ := C_transitive x
      exact ⟨⟨c, hc⟩, hx⟩
    have := MulAction.index_stabilizer C (0 : Fin 8)
    rw [horb, Set.ncard_univ, Nat.card_fin] at this
    have h := Subgroup.index_dvd_card (MulAction.stabilizer C (0 : Fin 8))
    rwa [this] at h
  have hle := card_C_le
  have hpos : 0 < Nat.card C := Nat.card_pos
  omega

/-! ### The three factorisations, inside the group `G` -/

/-- `A`, `B`, `C` as subgroups of the group `G`. -/
abbrev A' : Subgroup G := A.subgroupOf G
abbrev B' : Subgroup G := B.subgroupOf G
abbrev C' : Subgroup G := C.subgroupOf G

lemma B_le_G : B ≤ G := inf_le_left
lemma C_le_G : C ≤ G := inf_le_left

lemma card_A' : Nat.card A' = 8 := by
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe A_le_G).toEquiv, card_A]
lemma card_B' : Nat.card B' = Nat.card B :=
  Nat.card_congr (Subgroup.subgroupOfEquivOfLe B_le_G).toEquiv
lemma card_C' : Nat.card C' = 168 := by
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe C_le_G).toEquiv, card_C]

lemma AB_eq : (A' : Set G) * (B' : Set G) = Set.univ := by
  refine Set.eq_univ_of_forall fun g => ?_
  have hmem : tr ((g : Perm (Fin 8)) 0) ∈ G := A_le_G ⟨_, rfl⟩
  refine Set.mem_mul.mpr ⟨⟨tr ((g : Perm (Fin 8)) 0), hmem⟩, ?_, ⟨tr ((g : Perm (Fin 8)) 0), hmem⟩⁻¹ * g, ?_, ?_⟩
  · exact Subgroup.mem_subgroupOf.mpr ⟨_, rfl⟩
  · rw [SetLike.mem_coe, Subgroup.mem_subgroupOf, mem_B]
    refine ⟨Subtype.coe_prop _, ?_⟩
    simp only [Subgroup.coe_mul, InvMemClass.coe_inv, tr_inv, Perm.coe_mul, Function.comp_apply,
      tr_apply]
    generalize (g : Perm (Fin 8)) 0 = a
    revert a; decide
  · simp

lemma BC_eq : (B' : Set G) * (C' : Set G) = Set.univ := by
  refine Set.eq_univ_of_forall fun g => ?_
  obtain ⟨c, hc, hc0⟩ := C_transitive ((g : Perm (Fin 8))⁻¹ 0)
  let c' : G := ⟨c, C_le_G hc⟩
  refine Set.mem_mul.mpr ⟨g * c', ?_, c'⁻¹, ?_, by simp⟩
  · rw [SetLike.mem_coe, Subgroup.mem_subgroupOf, mem_B]
    refine ⟨Subtype.coe_prop _, ?_⟩
    simp [c', hc0]
  · exact C'.inv_mem (Subgroup.mem_subgroupOf.mpr hc)

lemma disjoint_AB : Disjoint A' B' := by
  rw [Subgroup.disjoint_def]
  intro x hA hB
  rw [Subgroup.mem_subgroupOf] at hA hB
  obtain ⟨a, ha⟩ := hA
  have h0 := (mem_B.mp hB).2
  rw [← ha, tr_apply, zero_xor'] at h0
  apply Subtype.ext
  rw [← ha, h0, tr_zero]; rfl

lemma disjoint_AC : Disjoint A' C' := by
  rw [Subgroup.disjoint_def]
  intro x hA hC
  rw [Subgroup.mem_subgroupOf] at hA hC
  obtain ⟨a, ha⟩ := hA
  have hT := (mem_C.mp hC).2
  rw [← ha, T, mem_Pres] at hT
  simp only [tr_apply] at hT
  have key : ∀ a : Fin 8, (∀ x y z : Fin 8,
      harm x y z ^^^ a = harm (x ^^^ a) (y ^^^ a) (z ^^^ a)) → a = 0 := by decide
  have h0 : a = 0 := key a hT
  apply Subtype.ext
  rw [← ha, h0, tr_zero]; rfl

lemma card_G : Nat.card G = 1344 := by
  have h1 : Nat.card A' * Nat.card B' = Nat.card G :=
    (Subgroup.isComplement'_of_disjoint_and_mul_eq_univ disjoint_AB AB_eq).card_mul_card
  have h2 : Nat.card A' * Nat.card C' ≤ Nat.card G := by
    rw [← Nat.card_prod]
    exact Nat.card_le_card_of_injective _ (Subgroup.mul_injective_of_disjoint disjoint_AC)
  have h3 := card_B_le
  rw [card_A', card_B'] at h1
  rw [card_A', card_C'] at h2
  omega

lemma AC_eq : (A' : Set G) * (C' : Set G) = Set.univ := by
  have h : A'.IsComplement' C' :=
    Subgroup.isComplement'_of_card_mul_and_disjoint (by rw [card_A', card_C', card_G]) disjoint_AC
  refine Set.eq_univ_of_forall fun g => ?_
  obtain ⟨x, hx, -⟩ := (Subgroup.isComplement_iff_existsUnique.mp h) g
  exact Set.mem_mul.mpr ⟨x.1, x.1.2, x.2, x.2.2, hx⟩

lemma card_B'_eq : Nat.card B' = 168 := by
  have h1 : Nat.card A' * Nat.card B' = Nat.card G :=
    (Subgroup.isComplement'_of_disjoint_and_mul_eq_univ disjoint_AB AB_eq).card_mul_card
  rw [card_A', card_G] at h1
  omega

/-! ### The edge `(2, 7)` is missing in `A`, `B`, `C` -/

lemma not_hasEdge_A : ¬ HasEdge A' 2 7 := by
  rintro ⟨S, -, -, -, hpf, -, -⟩
  have h7 : 7 ∣ Nat.card S := Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp)
  have := h7.trans (Subgroup.card_subgroup_dvd_card S)
  rw [card_A'] at this
  omega

lemma not_hasEdge_B : ¬ HasEdge B' 2 7 := by
  have m1 : (⟨h₁, h₁_mem_G⟩ : G) ∈ B' :=
    Subgroup.mem_subgroupOf.mpr (mem_B.mpr ⟨h₁_mem_G, by decide⟩)
  have m2 : (⟨h₂, h₂_mem_G⟩ : G) ∈ B' :=
    Subgroup.mem_subgroupOf.mpr (mem_B.mpr ⟨h₂_mem_G, by decide⟩)
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  refine not_hasEdge_of_card_dvd_168 (card_B'_eq ▸ dvd_rfl) ⟨_, m1⟩ ⟨_, m2⟩
    (Subtype.ext (Subtype.ext h₁_pow)) (Subtype.ext (Subtype.ext h₂_pow)) ?_
  exact orderOf_eq_prime (Subtype.ext (Subtype.ext h₁₂_pow))
    (fun h => h₁₂_ne (congrArg (fun x : B' => ((x : G) : Perm (Fin 8))) h))

lemma not_hasEdge_C : ¬ HasEdge C' 2 7 := by
  have m1 : (⟨c₁, c₁_mem_G⟩ : G) ∈ C' := Subgroup.mem_subgroupOf.mpr c₁_mem_C
  have m2 : (⟨c₂, c₂_mem_G⟩ : G) ∈ C' := Subgroup.mem_subgroupOf.mpr c₂_mem_C
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  refine not_hasEdge_of_card_dvd_168 (card_C' ▸ dvd_rfl) ⟨_, m1⟩ ⟨_, m2⟩
    (Subtype.ext (Subtype.ext c₁_pow)) (Subtype.ext (Subtype.ext c₂_pow)) ?_
  exact orderOf_eq_prime (Subtype.ext (Subtype.ext c₁₂_pow))
    (fun h => c₁₂_ne (congrArg (fun x : C' => ((x : G) : Perm (Fin 8))) h))

/-! ### The edge `(2, 7)` is present in `G` -/

/-- The element `h₁` of order 7, in `G`. -/
def g₁ : G := ⟨h₁, h₁_mem_G⟩

/-- The Schmidt subgroup `F₂³ ⋊ C₇` of order 56. -/
def S : Subgroup G := A' ⊔ Subgroup.zpowers g₁

lemma orderOf_g₁ : orderOf g₁ = 7 :=
  orderOf_eq_prime (Subtype.ext h₁_pow) (fun h => by
    have := congrArg Subtype.val h; revert this; decide)

lemma card_S : Nat.card S = 56 := by
  have hle : Nat.card S ≤ 8 * 7 := by
    have h1 : ((S : Subgroup G) : Set G) = (A' : Set G) * (Subgroup.zpowers g₁ : Set G) :=
      Subgroup.normal_mul A' (Subgroup.zpowers g₁)
    have h2 := Set.natCard_mul_le (s := (A' : Set G)) (t := (Subgroup.zpowers g₁ : Set G))
    rw [← h1] at h2
    have h3 : Nat.card (Subgroup.zpowers g₁) = 7 := by rw [Nat.card_zpowers, orderOf_g₁]
    have h4 : Nat.card ((A' : Set G)) = 8 := card_A'
    have h5 : Nat.card ((Subgroup.zpowers g₁ : Set G)) = 7 := h3
    rw [h4, h5] at h2
    exact h2
  have h8 : 8 ∣ Nat.card S := by
    have := Subgroup.card_dvd_of_le (show A' ≤ S from le_sup_left)
    rwa [card_A'] at this
  have h7 : 7 ∣ Nat.card S := by
    have := Subgroup.card_dvd_of_le (show Subgroup.zpowers g₁ ≤ S from le_sup_right)
    rwa [Nat.card_zpowers, orderOf_g₁] at this
  have hpos : 0 < Nat.card S := Nat.card_pos
  omega

lemma hasEdge_G : HasEdge G 2 7 := by
  refine ⟨S, ?_⟩
  have hg : g₁ ∈ S := (show Subgroup.zpowers g₁ ≤ S from le_sup_right) (Subgroup.mem_zpowers g₁)
  have ht : tr 1 ∈ G := A_le_G ⟨1, rfl⟩
  have hn : (⟨tr 1, ht⟩ : G) ∈ A' := Subgroup.mem_subgroupOf.mpr ⟨1, rfl⟩
  have hnS : (⟨tr 1, ht⟩ : G) ∈ S := (show A' ≤ S from le_sup_left) hn
  have hcardN : Nat.card (A'.subgroupOf S) = 8 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (show A' ≤ S from le_sup_left)).toEquiv, card_A']
  refine isSchmidt_of_card_56 card_S (A'.subgroupOf S) hcardN ⟨g₁, hg⟩ ⟨_, hnS⟩ ?_ ?_ ?_
  · exact Subtype.ext (Subtype.ext h₁_pow)
  · exact Subgroup.mem_subgroupOf.mpr hn
  · intro h
    have := congrArg (fun x : S => ((x : G) : Perm (Fin 8))) h
    revert this
    simp only [g₁, Subgroup.coe_mul]
    decide

/-! ### The answer to Problem 20.66 is negative -/

/-- **Kourovka Notebook, Problem 20.66 has a negative answer.** There is a finite group `G` with
subgroups `A`, `B`, `C` such that `G = AB = AC = BC`, and an edge of the `N`-critical graph of `G`
that is not an edge of the `N`-critical graph of `A`, `B` or `C`. -/
theorem kourovka_20_66 :
    ¬ ∀ (Γ : Type) [Group Γ] [Finite Γ] (A B C : Subgroup Γ),
      (A : Set Γ) * (B : Set Γ) = Set.univ → (A : Set Γ) * (C : Set Γ) = Set.univ →
      (B : Set Γ) * (C : Set Γ) = Set.univ →
      ∀ p q : ℕ, HasEdge Γ p q ↔ HasEdge A p q ∨ HasEdge B p q ∨ HasEdge C p q := by
  intro h
  rcases (h G A' B' C' AB_eq AC_eq BC_eq 2 7).mp hasEdge_G with h | h | h
  · exact not_hasEdge_A h
  · exact not_hasEdge_B h
  · exact not_hasEdge_C h

end Concrete

end Kourovka2066
