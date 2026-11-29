import Mathlib

namespace PEqualNP.Outside.L_lib_3238

open scoped BigOperators
open Finset

noncomputable section

lemma characterSum {q : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z q) (m : ℕ) :
    (∑ c : Fin q, z ^ (m * c.val)) = if q ∣ m then (q : ℂ) else 0 := by
  classical
  simp_rw [pow_mul]
  by_cases h : q ∣ m
  · simp [h, (hz.pow_eq_one_iff_dvd m).2 h]
  · rw [if_neg h, Fin.sum_univ_eq_sum_range]
    have hne : z ^ m - 1 ≠ 0 := sub_ne_zero.mpr fun he => h (hz.dvd_of_pow_eq_one _ he)
    apply (mul_eq_zero.mp ?_).resolve_right hne
    rw [geom_sum_mul, ← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow, sub_self]

lemma rationalRetract : ∃ L : ℂ →ₗ[ℚ] ℚ, L 1 = 1 := by
  exact Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℂ) ≠ 0)

lemma characterFiber {V B : Type*} [Fintype V] [Fintype B] [DecidableEq B]
    (b : V → B) (a : V → ℕ) (q : ℕ) (z : ℂ) :
    (∑ y : B → Fin q, z ^ (∑ v, a v * (y (b v)).val)) =
      ∏ j : B, ∑ c : Fin q, z ^ ((∑ v ∈ univ.filter (fun v => b v = j), a v) * c.val) := by
  classical
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [← Finset.sum_fiberwise univ b (fun v => a v * (y (b v)).val)]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v hv
  rw [(Finset.mem_filter.mp hv).2]

-- The ordered-pair count is the usual edge count. The swap argument follows
-- L_meta_904.lean at f5af6439e81447c10d261db825e8a2cfaf42ebc4.
lemma orderedEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
    letI := Classical.propDecidable
    ((univ : Finset (Fin n × Fin n)).filter
      (fun p => p.1.val < p.2.val ∧ G.Adj p.1 p.2)).card = G.edgeSet.ncard := by
  classical
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let all := (univ : Finset (Fin n × Fin n)).filter (fun p => G.Adj p.1 p.2)
  let lt := fun p : Fin n × Fin n => p.1.val < p.2.val
  let lo := all.filter lt
  let hi := all.filter (fun p => ¬lt p)
  have hlo : lo = univ.filter (fun p => lt p ∧ G.Adj p.1 p.2) := by
    ext p
    simp [lo, all, and_comm]
  have hs : lo.card + hi.card = all.card := Finset.card_filter_add_card_filter_not lt
  have hswap : hi.card = lo.card := by
    apply Finset.card_nbij Prod.swap
    · rintro ⟨u,v⟩ h
      simp [hi, all, lt] at h
      simp [lo, all, lt, h.1.symm, lt_of_le_of_ne h.2 (Ne.symm h.1.ne)]
    · intro a _ b _ hab
      exact Prod.swap_injective hab
    · rintro ⟨u,v⟩ h
      simp [lo, all, lt] at h
      exact ⟨(v,u), by simp [hi, all, lt, h.1.symm, h.2.le], rfl⟩
  have ht := G.two_mul_card_edgeFinset
  change 2 * G.edgeFinset.card = all.card at ht
  rw [SimpleGraph.edgeFinset, Set.toFinset_card] at ht
  rw [← Nat.card_eq_fintype_card] at ht
  change 2 * G.edgeSet.ncard = all.card at ht
  change (univ.filter (fun p => lt p ∧ G.Adj p.1 p.2)).card = _
  rw [← hlo]
  exact Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 1) (by
    calc
      2 * lo.card = lo.card + hi.card := by rw [hswap, two_mul]
      _ = all.card := hs
      _ = 2 * G.edgeSet.ncard := ht.symm)

def equalColorEquiv {V C : Type*} (G : SimpleGraph V) :
    {x : V → C // ∀ u v, G.Adj u v → x u = x v} ≃ (G.ConnectedComponent → C) where
  toFun x := Quot.lift x.val (by
    intro u v huv
    rw [G.reachable_iff_reflTransGen] at huv
    induction huv with
    | refl => rfl
    | tail _ h hv => exact hv.trans (x.property _ _ h))
  invFun y := ⟨y ∘ G.connectedComponentMk,
    fun _ _ h => congrArg y (SimpleGraph.ConnectedComponent.sound h.reachable)⟩
  left_inv _ := by rfl
  right_inv y := by
    funext j
    induction j using SimpleGraph.ConnectedComponent.ind with
    | h v => rfl

lemma componentBound {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Fintype.card V ≤ G.edgeSet.ncard + Nat.card G.ConnectedComponent := by
  classical
  letI := Fintype.ofFinite G.ConnectedComponent
  rw [Fintype.card_eq_nat_card (α := V), ← SimpleGraph.sum_connectedComponent_ncard_supp
    (G := G), ← SimpleGraph.sum_connectedComponent_ncard_edgeSet,
    ← Fintype.card_eq_nat_card (α := G.ConnectedComponent)]
  conv_rhs => rw [Fintype.card_eq_sum_ones, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  exact j.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one

lemma componentCharge {V B : Type*} [Fintype V] [Fintype B] [DecidableEq B]
    (b : V → B) (hb : Function.Surjective b) (a : V → ℕ) (ha : ∀ v, 0 < a v)
    {q k : ℕ} (hq : 0 < q) (h : ∑ v, a v = q * k)
    (hcard : k < Fintype.card B) :
    ∃ j : B, ¬ q ∣ ∑ v ∈ univ.filter (fun v => b v = j), a v := by
  classical
  by_contra! hd
  have hsum := Finset.sum_fiberwise univ b a
  have hl : ∀ j : B, q ≤ ∑ v ∈ univ.filter (fun v => b v = j), a v := by
    intro j
    obtain ⟨v, hv⟩ := hb j
    apply Nat.le_of_dvd _ (hd j)
    exact (ha v).trans_le (Finset.single_le_sum (fun i _ => Nat.zero_le (a i)) (by simp [hv]))
  have hc := Finset.sum_le_sum (s := (univ : Finset B)) (fun j _ => hl j)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hsum, h] at hc
  have hc' : q * Fintype.card B ≤ q * k := by simpa [Nat.mul_comm] using hc
  exact (Nat.not_le_of_gt hcard) ((Nat.mul_le_mul_left_iff hq).1 hc')

lemma subgraphEdgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (t : Finset (Sym2 V)) (ht : t ⊆ G.edgeFinset) :
    (SimpleGraph.fromEdgeSet (t : Set (Sym2 V))).edgeSet = t := by
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  ext e
  constructor
  · exact fun he => he.1
  · intro he
    exact ⟨he, SimpleGraph.not_isDiag_of_mem_edgeSet (G := G)
      (SimpleGraph.mem_edgeFinset.mp (ht he))⟩

open scoped Classical in
lemma charEqualGraph {V : Type*} [Fintype V] {q : ℕ} (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [DecidableEq G.ConnectedComponent]
    (a : V → ℕ) {z : ℂ} (hz : IsPrimitiveRoot z q) :
    (∑ x : {x : V → Fin q // ∀ u v, G.Adj u v → x u = x v},
      z ^ (∑ v, a v * (x.val v).val)) =
      ∏ j : G.ConnectedComponent,
        if q ∣ ∑ v ∈ univ.filter (fun v => G.connectedComponentMk v = j), a v
        then (q : ℂ) else 0 := by
  classical
  rw [← Fintype.sum_equiv (equalColorEquiv G).symm
    (fun y => z ^ (∑ v, a v * (y (G.connectedComponentMk v)).val)) _ (fun _ => rfl)]
  rw [characterFiber]
  simp only [characterSum hz]

open scoped Classical in
def relationScore {V C A : Type*} [Fintype V] [Fintype C] [AddCommMonoid A]
    (f : (V → C) → A) (r : V → V → Prop) (s : C → C → Prop) : A :=
  ∑ x, if ∀ u v, r u v → s (x u) (x v) then f x else 0

def charScore {V : Type*} [Fintype V] {q : ℕ} (a : V → ℕ) (z : ℂ)
    (G : SimpleGraph V) : ℂ :=
  relationScore (fun x : V → Fin q => z ^ (∑ v, a v * (x v).val)) G.Adj Ne

def charMono {V : Type*} [Fintype V] {q : ℕ} (a : V → ℕ) (z : ℂ)
    (G : SimpleGraph V) : ℂ :=
  relationScore (fun x : V → Fin q => z ^ (∑ v, a v * (x v).val)) G.Adj Eq

open scoped Classical in
lemma charMono_subtype {V : Type*} [Fintype V] {q : ℕ}
    (a : V → ℕ) (z : ℂ) (G : SimpleGraph V) :
    charMono (q := q) a z G =
      ∑ x : {x : V → Fin q // ∀ u v, G.Adj u v → x u = x v},
        z ^ (∑ v, a v * (x.val v).val) := by
  classical
  let p (x : V → Fin q) := ∀ u v, G.Adj u v → x u = x v
  let w (x : V → Fin q) := z ^ (∑ v, a v * (x v).val)
  calc
    _ = ∑ x, if p x then w x else 0 := by
      unfold charMono relationScore
      apply Finset.sum_congr rfl
      intro x _
      split <;> rfl
    _ = _ := by
      rw [← Finset.sum_filter p w, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]

lemma charMono_small {V : Type*} [Fintype V] {q k : ℕ}
    (a : V → ℕ) (ha : ∀ v, 0 < a v) (hsum : ∑ v, a v = q * k)
    (hq : 0 < q) {z : ℂ} (hz : IsPrimitiveRoot z q)
    (G : SimpleGraph V) (he : G.edgeSet.ncard + k < Fintype.card V) :
    charMono (q := q) a z G = 0 := by
  classical
  letI := Fintype.ofFinite G.ConnectedComponent
  have hcard : k < Fintype.card G.ConnectedComponent := by
    have h := componentBound G
    rw [← Fintype.card_eq_nat_card] at h
    omega
  obtain ⟨j, hj⟩ := componentCharge G.connectedComponentMk
    (by exact Quot.mk_surjective) a ha hq hsum hcard
  rw [charMono_subtype, charEqualGraph G a hz]
  apply Finset.prod_eq_zero (i := j) (by simp)
  simp [hj]

def edgeEq {V C : Type*} (x : V → C) : Sym2 V → Prop :=
  Sym2.lift ⟨fun u v => x u = x v, fun _ _ => propext eq_comm⟩

lemma edgeEq_mk {V C : Type*} (x : V → C) (u v : V) :
    edgeEq x s(u,v) ↔ x u = x v := Iff.rfl

open scoped Classical in
lemma indicatorProd {I R : Type*} [CommRing R] (s : Finset I) (p : I → Prop)
    [DecidablePred p] [Decidable (∀ e ∈ s, p e)] :
    (∏ e ∈ s, if p e then (1 : R) else 0) = if ∀ e ∈ s, p e then 1 else 0 := by
  classical
  by_cases h : ∀ e ∈ s, p e
  · rw [if_pos h]
    exact Finset.prod_eq_one (fun e he => if_pos (h e he))
  · rw [if_neg h]
    push_neg at h
    obtain ⟨e, he, hp⟩ := h
    exact Finset.prod_eq_zero he (if_neg hp)

open scoped Classical in
lemma scoreExpansion {V C A : Type*} [Fintype V] [Fintype C] [CommRing A]
    (f : (V → C) → A) (G : SimpleGraph V) [Fintype G.edgeSet] :
    relationScore f G.Adj Ne =
    ∑ t ∈ G.edgeFinset.powerset, (-1 : A) ^ t.card *
      relationScore f (SimpleGraph.fromEdgeSet (t : Set (Sym2 V))).Adj Eq := by
  classical
  let I := fun (x : V → C) (e : Sym2 V) => if edgeEq x e then (1 : A) else 0
  have hmono (t : Finset (Sym2 V)) (ht : t ⊆ G.edgeFinset) (x : V → C) :
      (∀ u v, (SimpleGraph.fromEdgeSet (t : Set (Sym2 V))).Adj u v → x u = x v)
      ↔ ∀ e ∈ t, edgeEq x e := by
    have hE := subgraphEdgeFinset G t ht
    constructor
    · intro h e he
      have he' : e ∈ (SimpleGraph.fromEdgeSet (t : Set (Sym2 V))).edgeSet := by
        rwa [hE]
      induction e using Sym2.ind with
      | h u v => exact (edgeEq_mk x u v).mpr (h u v he')
    · intro h u v huv
      apply (edgeEq_mk x u v).mp (h s(u,v) _)
      rw [← Finset.mem_coe, ← hE]
      exact huv
  have hp (x : V → C) : (∀ u v, G.Adj u v → x u ≠ x v) ↔
      ∀ e ∈ G.edgeFinset, ¬ edgeEq x e := by
    constructor
    · intro h e
      induction e using Sym2.ind with
      | h u v => exact fun he hx => h u v (SimpleGraph.mem_edgeFinset.mp he) ((edgeEq_mk x u v).mp hx)
    · intro h u v huv hx
      exact h s(u,v) (SimpleGraph.mem_edgeFinset.mpr huv) ((edgeEq_mk x u v).mpr hx)
  have hp' (x : V → C) :
      (∏ e ∈ G.edgeFinset, (1 - I x e)) =
        if ∀ u v, G.Adj u v → x u ≠ x v then 1 else 0 := by
    simp only [hp]
    calc
      _ = ∏ e ∈ G.edgeFinset, if ¬edgeEq x e then (1 : A) else 0 := by
        apply Finset.prod_congr rfl
        intro e _
        by_cases he : edgeEq x e <;> simp [I, he]
      _ = _ := indicatorProd G.edgeFinset (fun e => ¬edgeEq x e)
  unfold relationScore
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have hsum := Finset.prod_sub (fun _ => (1 : A)) (I x) G.edgeFinset
  simp only [Finset.prod_const_one, mul_one] at hsum
  calc
    _ = (∏ e ∈ G.edgeFinset, (1 - I x e)) * f x := by
      rw [hp']
      split <;> simp
    _ = _ := by
      rw [hsum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t ht
      rw [show (∏ e ∈ t, I x e) = _ from indicatorProd t (edgeEq x)]
      simp only [← hmono t (Finset.mem_powerset.mp ht)]
      split <;> simp [mul_assoc]

lemma charExpansion {V : Type*} [Fintype V] {q : ℕ}
    (a : V → ℕ) (z : ℂ) (G : SimpleGraph V) [Fintype G.edgeSet] :
    charScore (q := q) a z G =
    ∑ t ∈ G.edgeFinset.powerset, (-1 : ℂ) ^ t.card *
      charMono (q := q) a z (SimpleGraph.fromEdgeSet (t : Set (Sym2 V))) :=
  scoreExpansion (fun x : V → Fin q => z ^ (∑ v, a v * (x v).val)) G

open Equiv Equiv.Perm in
open scoped Classical in
lemma determinantReduction {X : Type*} [Fintype X] {q : ℕ} (hq : 2 ≤ q+1)
    (x : X → Fin (q+1) → Fin q) (w : X → ℚ)
    (h : ∀ σ : Perm (Fin (q+1)), ¬ (σ.IsCycle ∧ σ.support = univ) →
      (∑ a, if ∀ i, x a (σ i) = x a i then w a else 0) = 0) :
    (∑ a, if ∀ i j, x a i = x a j then w a else 0) = 0 := by
  classical
  let s : Finset (Perm (Fin (q+1))) :=
    univ.filter fun σ => σ.IsCycle ∧ σ.support = univ
  have hs : 0 < s.card :=
    Finset.card_pos.mpr ⟨finRotate (q+1), by
      simp [s, isCycle_finRotate_of_le hq, support_finRotate_of_le hq]⟩
  have horbit (σ : Perm (Fin (q+1))) (hσ : σ ∈ s) (a : X) :
      (∀ i, x a (σ i) = x a i) ↔ ∀ i j, x a i = x a j := by
    have hσ' : σ.IsCycle ∧ σ.support = univ := (Finset.mem_filter.mp hσ).2
    have hm (i : Fin (q+1)) : σ i ≠ i :=
      Equiv.Perm.mem_support.mp (by simp [hσ'.2])
    refine ⟨fun he i j => ?_, fun he i => he _ _⟩
    obtain ⟨n, hn⟩ := hσ'.1.exists_pow_eq (hm i) (hm j)
    have hind (k : ℕ) : x a ((σ ^ k) i) = x a i := by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, he, ih]
    exact (hind n).symm.trans (congrArg (x a) hn)
  let M (a : X) : Matrix (Fin (q+1)) (Fin (q+1)) ℚ :=
    fun i j => if x a i = x a j then 1 else 0
  have hmzero (a : X) : (M a).det = 0 := by
    have hni : ¬ Function.Injective (x a) := by
      intro hi
      have hh := Fintype.card_le_of_injective _ hi
      simpa using hh
    obtain ⟨i, j, he, hn⟩ := Function.not_injective_iff.mp hni
    exact Matrix.det_zero_of_row_eq hn (funext fun k => by simp [M, he])
  have hprod (a : X) (σ : Perm (Fin (q+1))) :
      (∏ i, M a (σ i) i) = if ∀ i, x a (σ i) = x a i then 1 else 0 := by
    by_cases he : ∀ i, x a (σ i) = x a i
    · simp [M, he]
    · obtain ⟨i, hi⟩ := not_forall.mp he
      rw [if_neg he]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [M, hi])
  have hz : (∑ a, w a * (M a).det) = 0 := by simp [hmzero]
  simp only [Matrix.det_apply', hprod, Finset.mul_sum] at hz
  rw [Finset.sum_comm] at hz
  have ht (σ : Perm (Fin (q+1))) :
      (∑ a, w a * ((σ.sign : ℤ) : ℚ) *
            (if ∀ i, x a (σ i) = x a i then 1 else 0)) =
        ((σ.sign : ℤ) : ℚ) *
          ∑ a, if ∀ i, x a (σ i) = x a i then w a else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    split <;> simp [mul_comm]
  simp_rw [← mul_assoc, ht] at hz
  rw [← Finset.sum_filter_add_sum_filter_not (s := (univ : Finset (Perm (Fin (q+1)))))
    (p := fun σ => σ.IsCycle ∧ σ.support = univ)] at hz
  have hother : (∑ σ ∈ univ.filter (fun σ : Perm (Fin (q+1)) =>
      ¬ (σ.IsCycle ∧ σ.support = univ)), ((σ.sign : ℤ) : ℚ) *
        ∑ a, if ∀ i, x a (σ i) = x a i then w a else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro σ hσ
    rw [h σ (Finset.mem_filter.mp hσ).2, mul_zero]
  rw [hother, add_zero] at hz
  change (∑ σ ∈ s, _) = 0 at hz
  let t : ℚ := ∑ a, if ∀ i j, x a i = x a j then w a else 0
  have heq : (∑ σ ∈ s, ((σ.sign : ℤ) : ℚ) *
      ∑ a, if ∀ i, x a (σ i) = x a i then w a else 0) =
      ∑ _σ ∈ s, (-(-1 : ℚ) ^ (q+1)) * t := by
    apply Finset.sum_congr rfl
    intro σ hσ
    have hσ' : σ.IsCycle ∧ σ.support = univ := (Finset.mem_filter.mp hσ).2
    simp only [horbit σ hσ, hσ'.1.sign, hσ'.2, card_univ, Fintype.card_fin]
    push_cast
    rfl
  rw [heq, Finset.sum_const, nsmul_eq_mul] at hz
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by exact_mod_cast hs.ne'))).resolve_left
    (neg_ne_zero.mpr (pow_ne_zero _ (by norm_num)))

lemma charScore_small {V : Type*} [Fintype V] {q k : ℕ}
    (a : V → ℕ) (ha : ∀ v, 0 < a v) (hsum : ∑ v, a v = q * k)
    (hq : 0 < q) {z : ℂ} (hz : IsPrimitiveRoot z q)
    (G : SimpleGraph V) (he : G.edgeSet.ncard + k < Fintype.card V) :
    charScore (q := q) a z G = 0 := by
  classical
  rw [charExpansion]
  apply Finset.sum_eq_zero
  intro t ht
  have ht' := Finset.mem_powerset.mp ht
  rw [charMono_small a ha hsum hq hz, mul_zero]
  rw [subgraphEdgeFinset G t ht', Set.ncard_coe_finset]
  apply lt_of_le_of_lt (Nat.add_le_add_right (Finset.card_le_card ht') _)
  simpa [SimpleGraph.edgeFinset, Set.toFinset_card, ← Nat.card_eq_fintype_card] using he

lemma charScore_sharp {V : Type*} [Fintype V] {q k e : ℕ}
    (a : V → ℕ) (ha : ∀ v, 0 < a v) (hsum : ∑ v, a v = q * k)
    (hq : 0 < q) {z : ℂ} (hz : IsPrimitiveRoot z q)
    (G : SimpleGraph V) (he : G.edgeSet.ncard = e) (hne : e + k = Fintype.card V)
    (hm : charMono (q := q) a z G = (q : ℂ)^k) :
    charScore (q := q) a z G = (-1 : ℂ)^e * (q : ℂ)^k := by
  classical
  have hE : G.edgeFinset.card = e := by
    rw [SimpleGraph.edgeFinset, Set.toFinset_card, ← Nat.card_eq_fintype_card]
    exact he
  rw [charExpansion, Finset.sum_eq_single G.edgeFinset]
  · rw [hE, SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet, hm]
  · intro t ht hne'
    have ht' := Finset.mem_powerset.mp ht
    rw [charMono_small a ha hsum hq hz, mul_zero]
    rw [subgraphEdgeFinset G t ht', Set.ncard_coe_finset, ← hne]
    apply Nat.add_lt_add_right
    rw [← hE]
    exact Finset.card_lt_card (ssubset_of_subset_of_ne ht' hne')
  · simp

def listedEdges {V : Type*} (parts : List (List V)) : List (Sym2 V) :=
  parts.flatMap fun l => (l.zip l.tail).map fun p => s(p.1,p.2)

def listedGraph {V : Type*} (parts : List (List V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | e ∈ listedEdges parts}

lemma zipTailMem {V : Type*} {l : List V} {u v : V} :
    (u,v) ∈ l.zip l.tail ↔
      ∃ (i : ℕ) (hi : i+1 < l.length), l[i]'(by omega) = u ∧ l[i+1] = v := by
  rw [List.mem_iff_getElem]
  have hl : (l.zip l.tail).length = l.length - 1 := by
    simp [List.length_zip, Nat.min_eq_right (Nat.sub_le _ _)]
  constructor
  · rintro ⟨i, hi, he⟩
    have hi' : i+1 < l.length := by omega
    refine ⟨i, hi', ?_⟩
    rw [List.getElem_zip, List.getElem_tail] at he
    exact Prod.mk.inj he
  · rintro ⟨i, hi, hu, hv⟩
    refine ⟨i, by omega, ?_⟩
    rw [List.getElem_zip, List.getElem_tail, hu, hv]

lemma listedGraph_adj {V : Type*} {parts : List (List V)} (hn : parts.flatten.Nodup)
    (u v : V) :
    (listedGraph parts).Adj u v ↔ ∃ p ∈ parts,
      (u,v) ∈ p.zip p.tail ∨ (v,u) ∈ p.zip p.tail := by
  classical
  have hh (p : List V) (hp : p ∈ parts) (a b : V) (hab : (a,b) ∈ p.zip p.tail) : a ≠ b := by
    obtain ⟨i, hi, ha, hb⟩ := zipTailMem.mp hab
    have hpn := (List.nodup_flatten.mp hn).1 p hp
    intro he
    have hh := (List.nodup_iff_injective_get.mp hpn) (show
      p.get ⟨i, by omega⟩ = p.get ⟨i+1, hi⟩ from ha.trans (he.trans hb.symm))
    exact Nat.ne_of_lt (Nat.lt_succ_self i) (congrArg Fin.val hh)
  rw [listedGraph, SimpleGraph.fromEdgeSet_adj]
  simp only [listedEdges, Set.mem_setOf_eq, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨⟨p, hp, ⟨⟨a,b⟩, hab, he⟩⟩, _⟩
    rcases (Sym2.mk_eq_mk_iff (p := (a,b)) (q := (u,v))).mp he with he' | he'
    · exact ⟨p, hp, Or.inl (he' ▸ hab)⟩
    · change (a,b) = (v,u) at he'
      exact ⟨p, hp, Or.inr (he' ▸ hab)⟩
  · rintro ⟨p, hp, h | h⟩
    · exact ⟨⟨p, hp, ⟨(u,v), h, rfl⟩⟩, hh p hp u v h⟩
    · exact ⟨⟨p, hp, ⟨(v,u), h, Sym2.eq_swap⟩⟩, (hh p hp v u h).symm⟩

lemma listedGraph_eqColor {V C : Type*} {parts : List (List V)} (hn : parts.flatten.Nodup)
    (x : V → C) :
    (∀ u v, (listedGraph parts).Adj u v → x u = x v) ↔
      ∀ p ∈ parts, ∀ u ∈ p, ∀ v ∈ p, x u = x v := by
  constructor
  · intro h p hp u hu v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    have ha (k : ℕ) (hk : k < p.length) : x (p[k]) = x (p[0]'(by omega)) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        have he := zipTailMem.mpr ⟨k, hk, rfl, rfl⟩
        exact (h _ _ ((listedGraph_adj hn _ _).2 ⟨p, hp, Or.inl he⟩)).symm.trans
          (ih (by omega))
    exact (ha i hi).trans (ha j hj).symm
  · intro h u v hu
    obtain ⟨p, hp, he | he⟩ := (listedGraph_adj hn u v).1 hu
    · obtain ⟨i, hi, rfl, rfl⟩ := zipTailMem.mp he
      exact h p hp _ (List.getElem_mem _) _ (List.getElem_mem _)
    · obtain ⟨i, hi, rfl, rfl⟩ := zipTailMem.mp he
      exact h p hp _ (List.getElem_mem _) _ (List.getElem_mem _)

open scoped Classical in
def fiberLists {V B : Type*} [Fintype V] [Fintype B] [DecidableEq B] (b : V → B) :
    List (List V) :=
  (univ : Finset B).toList.map fun j => (univ.filter fun v => b v = j).toList

open scoped Classical in
lemma fiberLists_nodup {V B : Type*} [Fintype V] [Fintype B] [DecidableEq B] (b : V → B) :
    (fiberLists b).flatten.Nodup := by
  classical
  rw [fiberLists, List.nodup_flatten]
  constructor
  · intro l hl
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl
    exact Finset.nodup_toList _
  · rw [List.pairwise_map]
    apply List.Pairwise.imp _ (Finset.nodup_toList (univ : Finset B))
    intro i j hij
    apply List.disjoint_left.mpr
    intro v hi hj
    apply hij
    simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact hi.symm.trans hj

open scoped Classical in
lemma fiberLists_cover {V B : Type*} [Fintype V] [Fintype B] [DecidableEq B] (b : V → B) (v : V) :
    v ∈ (fiberLists b).flatten := by
  classical
  rw [fiberLists, List.mem_flatten]
  exact ⟨(univ.filter fun w => b w = b v).toList, List.mem_map.mpr ⟨b v, by simp, rfl⟩,
    by simp⟩

open scoped Classical in
lemma fiberLists_eqColor {V B C : Type*} [Fintype V] [Fintype B] [DecidableEq B]
    (b : V → B) (x : V → C) :
    (∀ u v, (listedGraph (fiberLists b)).Adj u v → x u = x v) ↔
      ∀ u v, b u = b v → x u = x v := by
  classical
  rw [listedGraph_eqColor (fiberLists_nodup b)]
  constructor
  · intro h u v he
    exact h (univ.filter fun w => b w = b v).toList
      (List.mem_map.mpr ⟨b v, by simp, rfl⟩) u (by simp [he]) v (by simp)
  · intro h p hp u hu v hv
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
    simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    exact h u v (hu.trans hv.symm)

open scoped Classical in
lemma fiberGraphComponents {V B : Type*} [Fintype V] [Fintype B] [DecidableEq B]
    (b : V → B) (hb : Function.Surjective b) :
    ∃ e : (listedGraph (fiberLists b)).ConnectedComponent ≃ B,
      ∀ v, e ((listedGraph (fiberLists b)).connectedComponentMk v) = b v := by
  classical
  let G := listedGraph (fiberLists b)
  let f := equalColorEquiv G ⟨b, (fiberLists_eqColor b b).2 (fun _ _ h => h)⟩
  have hf (v : V) : f (G.connectedComponentMk v) = b v := rfl
  have hi : Function.Injective f := by
    intro j k
    induction j, k using SimpleGraph.ConnectedComponent.ind₂ with
    | h u v =>
      intro he
      apply (fiberLists_eqColor b G.connectedComponentMk).1
      · intro a c hac
        exact SimpleGraph.ConnectedComponent.sound hac.reachable
      · exact (hf u).symm.trans (he.trans (hf v))
  have hs : Function.Surjective f := by
    intro j
    obtain ⟨v, hv⟩ := hb j
    exact ⟨G.connectedComponentMk v, (hf v).trans hv⟩
  exact ⟨Equiv.ofBijective f ⟨hi, hs⟩, hf⟩

lemma listedEdges_length_add {V : Type*} (parts : List (List V))
    (h : ∀ l ∈ parts, l ≠ []) :
    (listedEdges parts).length + parts.length = parts.flatten.length := by
  induction parts with
  | nil => simp [listedEdges]
  | cons l ls ih =>
    have he := ih (fun l' hl' => h l' (by simp [hl']))
    have hp := h l (by simp)
    have hpos : 0 < l.length := List.length_pos_of_ne_nil hp
    simp only [listedEdges, List.flatMap_cons, List.length_append, List.length_map,
      List.length_zip, List.length_tail, min_eq_right (Nat.sub_le _ _),
      List.length_cons, List.flatten_cons] at he ⊢
    omega

open scoped Classical in
lemma fiberGraphEdges {V B : Type*} [Fintype V] [Fintype B] [DecidableEq B]
    (b : V → B) (hb : Function.Surjective b) :
    (listedGraph (fiberLists b)).edgeSet.ncard + Fintype.card B = Fintype.card V := by
  classical
  let parts := fiberLists b
  let G := listedGraph parts
  obtain ⟨e, _⟩ := fiberGraphComponents b hb
  have hlower := componentBound G
  rw [Nat.card_congr e, Nat.card_eq_fintype_card] at hlower
  have hbcard : parts.length = Fintype.card B := by simp [parts, fiberLists]
  have hvcard : parts.flatten.length = Fintype.card V := by
    have h : parts.flatten.toFinset = (univ : Finset V) := by
      ext v
      simpa only [List.mem_toFinset, Finset.mem_univ, iff_true] using fiberLists_cover b v
    rw [← List.toFinset_card_of_nodup (fiberLists_nodup b), h, Finset.card_univ]
  have hne : ∀ l ∈ parts, l ≠ [] := by
    intro l hl
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl
    obtain ⟨v, hv⟩ := hb j
    intro he
    have hm : v ∈ (univ.filter fun w => b w = j).toList := by simp [hv]
    simp [he] at hm
  have hlen := listedEdges_length_add parts hne
  rw [hbcard, hvcard] at hlen
  have hupper : G.edgeSet.ncard ≤ (listedEdges parts).length := by
    let E := (listedEdges parts).toFinset
    have he : G.edgeSet ⊆ (E : Set (Sym2 V)) := by
      intro t ht
      have ht' : t ∈ ({e | e ∈ listedEdges parts} : Set (Sym2 V)) \ Sym2.diagSet := by
        rwa [← SimpleGraph.edgeSet_fromEdgeSet]
      simpa [E] using ht'.1
    apply (Set.ncard_le_ncard he).trans
    rw [Set.ncard_coe_finset]
    exact List.toFinset_card_le _
  change G.edgeSet.ncard + Fintype.card B = Fintype.card V
  omega

open scoped Classical in
lemma chargesExist {V B : Type*} [Fintype V] [Fintype B] [DecidableEq B]
    (b : V → B) (hb : Function.Surjective b) (q : ℕ)
    (hsize : ∀ j, (univ.filter fun v => b v = j).card ≤ q) :
    ∃ a : V → ℕ, (∀ v, 0 < a v) ∧
      (∀ j, (∑ v ∈ univ.filter (fun v => b v = j), a v) = q) ∧
      (∑ v, a v) = q * Fintype.card B := by
  classical
  obtain ⟨r, hr⟩ := hb.hasRightInverse
  let S : B → Finset V := fun j => univ.filter fun v => b v = j
  let a : V → ℕ := fun v => 1 + if v = r (b v) then q - (S (b v)).card else 0
  have ha (j : B) : (∑ v ∈ S j, a v) = q := by
    have hmem : r j ∈ S j := by simp [S, hr j]
    unfold a
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hs : (∑ v ∈ S j, if v = r (b v) then q - (S (b v)).card else 0) =
        q - (S j).card := by
      rw [Finset.sum_eq_single (r j)]
      · simp [hr j]
      · intro v hv hn
        have hv' := (Finset.mem_filter.mp hv).2
        simp [hv', hn]
      · exact fun hn => (hn hmem).elim
    rw [hs]
    exact Nat.add_sub_of_le (hsize j)
  refine ⟨a, fun v => by simp [a], ha, ?_⟩
  rw [← Finset.sum_fiberwise univ b a]
  calc
    (∑ j, ∑ v ∈ S j, a v) = ∑ _j : B, q := Finset.sum_congr rfl (fun j _ => ha j)
    _ = _ := by simp [Nat.mul_comm]

lemma divFibers {n q : ℕ} (hq : 0 < q) :
    ∃ b : Fin n → Fin ((n+q-1)/q), Function.Surjective b ∧
      ∀ j, (univ.filter (fun v => b v = j)).card ≤ q := by
  classical
  have h (a : ℕ) : a < (n+q-1)/q ↔ a*q < n := by
    rw [Nat.lt_div_iff_mul_lt hq]
    have : n+q-1-(q-1) = n := by omega
    rw [this]
  let b (v : Fin n) : Fin ((n+q-1)/q) :=
    ⟨v.val / q, (h _).2 ((Nat.div_mul_le_self _ _).trans_lt v.isLt)⟩
  refine ⟨b, ?_, ?_⟩
  · intro j
    refine ⟨⟨j.val*q, (h _).1 j.isLt⟩, Fin.ext ?_⟩
    dsimp [b]
    exact Nat.mul_div_cancel _ hq
  · intro j
    let s := univ.filter (fun v => b v = j)
    let f (v : s) : Fin q := ⟨v.val.val % q, Nat.mod_lt _ hq⟩
    have hf : Function.Injective f := by
      intro u v he
      apply Subtype.ext
      apply Fin.ext
      have hd : u.val.val / q = v.val.val / q := congrArg Fin.val
        ((Finset.mem_filter.mp u.property).2.trans (Finset.mem_filter.mp v.property).2.symm)
      have hm : u.val.val % q = v.val.val % q := congrArg Fin.val he
      have hu := Nat.mod_add_div u.val.val q
      have hv := Nat.mod_add_div v.val.val q
      rw [hd, hm] at hu
      exact hu.symm.trans hv
    have hcard := Fintype.card_le_of_injective f hf
    rw [Fintype.card_coe, Fintype.card_fin] at hcard
    exact hcard

def Paths {V : Type*} (q : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ parts : List (List V), parts.flatten.Nodup ∧
    (∀ u : V, u ∈ parts.flatten) ∧ (∀ p ∈ parts, p.length ≤ q) ∧
    ∀ u v, G.Adj u v ↔ ∃ p ∈ parts,
      (u,v) ∈ p.zip p.tail ∨ (v,u) ∈ p.zip p.tail

open scoped Classical in
lemma fiberGraphPaths {V B : Type*} [Fintype V] [Fintype B] [DecidableEq B]
    (b : V → B) (q : ℕ) (hsize : ∀ j, (univ.filter fun v => b v = j).card ≤ q) :
    Paths q (listedGraph (fiberLists b)) := by
  classical
  refine ⟨fiberLists b, fiberLists_nodup b, fiberLists_cover b, ?_,
    listedGraph_adj (fiberLists_nodup b)⟩
  intro p hp
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
  simpa using hsize j

open scoped Classical in
lemma fiberGraphMono {V B : Type*} [Fintype V] [Fintype B] [DecidableEq B]
    {q : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z q)
    (b : V → B) (hb : Function.Surjective b) (a : V → ℕ)
    (ha : ∀ j, (∑ v ∈ univ.filter (fun v => b v = j), a v) = q) :
    charMono (q := q) a z (listedGraph (fiberLists b)) = (q : ℂ) ^ Fintype.card B := by
  classical
  let G := listedGraph (fiberLists b)
  letI := Fintype.ofFinite G.ConnectedComponent
  obtain ⟨e, he⟩ := fiberGraphComponents b hb
  change charMono (q := q) a z G = _
  rw [charMono_subtype, charEqualGraph G a hz]
  have hf (j : G.ConnectedComponent) :
      univ.filter (fun v => G.connectedComponentMk v = j) =
        univ.filter (fun v => b v = e j) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← e.injective.eq_iff, he]
  simp_rw [hf, ha, dvd_refl, ite_true, Finset.prod_const, Finset.card_univ]
  rw [Fintype.card_congr e]

open scoped Classical in
def properScore {V C : Type*} [Fintype V] [Fintype C]
    (f : (V → C) → ℚ) (G : SimpleGraph V) : ℚ :=
  relationScore f G.Adj Ne

lemma retractScore {V : Type*} [Fintype V] {q : ℕ}
    (L : ℂ →ₗ[ℚ] ℚ) (a : V → ℕ) (z : ℂ) (G : SimpleGraph V) :
    properScore (fun x : V → Fin q => L (z ^ (∑ v, a v * (x v).val))) G =
    L (charScore (q := q) a z G) := by
  classical
  unfold properScore charScore relationScore
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro x _
  split <;> simp_all

lemma witnessResult {n q : ℕ} (hq : 0 < q) :
    let k := (n+q-1)/q
    let e := n-k
    ∃ f : (Fin n → Fin q) → ℚ,
      (∀ G : SimpleGraph (Fin n), G.edgeSet.ncard < e → properScore f G = 0) ∧
      ∃ P : SimpleGraph (Fin n), Paths q P ∧ P.edgeSet.ncard = e ∧
        properScore f P = (-1 : ℚ)^e * (q : ℚ)^k := by
  classical
  dsimp only
  obtain ⟨b, hb, hsize⟩ := divFibers (n := n) hq
  obtain ⟨a, ha, hab, has⟩ := chargesExist b hb q hsize
  letI : NeZero q := ⟨hq.ne'⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ q
  obtain ⟨L, hL⟩ := rationalRetract
  let k := (n+q-1)/q
  let P := listedGraph (fiberLists b)
  have he := fiberGraphEdges b hb
  have he' : P.edgeSet.ncard + k = n := by simpa [P, k] using he
  have hP : P.edgeSet.ncard = n-k := by omega
  have hnk : n-k+k = n := by omega
  refine ⟨fun x => L (z ^ (∑ v, a v * (x v).val)), ?_, P,
    fiberGraphPaths b q hsize, hP, ?_⟩
  · intro G hG
    rw [retractScore, charScore_small a ha has hq hz, map_zero]
    simpa [k] using (show G.edgeSet.ncard + k < n by omega)
  · have hm := fiberGraphMono hz b hb a hab
    have hr := charScore_sharp a ha has hq hz P hP (by simpa [k] using hnk) hm
    rw [retractScore, hr, Fintype.card_fin]
    let c := (-1 : ℚ)^(n-k) * (q : ℚ)^k
    have hc : ((c : ℚ) : ℂ) = (-1 : ℂ)^(n-k) * (q : ℂ)^k := by
      push_cast [c]
      rfl
    rw [← hc, show ((c : ℚ) : ℂ) = c • (1 : ℂ) by simp, map_smul, hL]
    simp [c, k]

def splitAfter {V : Type*} (R : V → V → Bool) (a : V) :
    List V → List V × List (List V)
  | [] => ([], [])
  | b :: l =>
    let (head, rest) := splitAfter R b l
    if R a b then (b :: head, rest) else ([], (b :: head) :: rest)

def splitPaths {V : Type*} (R : V → V → Bool) : List V → List (List V)
  | [] => []
  | a :: l => let (head, rest) := splitAfter R a l; (a :: head) :: rest

lemma splitPaths_flatten {V : Type*} (R : V → V → Bool) (l : List V) :
    (splitPaths R l).flatten = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      cases he : splitAfter R b l with
      | mk head rest =>
        rw [splitPaths, he] at ih
        cases hab : R a b <;> simp [splitPaths, splitAfter, he, hab] at * <;> simp [ih]

lemma splitPaths_edges {V : Type*} (T : Sym2 V → Bool) (l : List V) :
    listedEdges (splitPaths (fun a b => T s(a,b)) l) =
      ((l.zip l.tail).map fun p => s(p.1,p.2)).filter T := by
  let R : V → V → Bool := fun a b => T s(a,b)
  change listedEdges (splitPaths R l) = _
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      cases he : splitAfter R b l with
      | mk head rest =>
        rw [splitPaths, he] at ih
        cases hab : T s(a,b)
        · simpa [splitPaths, splitAfter, he, show R a b = false from hab, hab,
            listedEdges] using ih
        · simpa [splitPaths, splitAfter, he, show R a b = true from hab, hab,
            listedEdges] using congrArg (List.cons s(a,b)) ih

lemma splitAll_flatten {V : Type*} (R : V → V → Bool) (parts : List (List V)) :
    (parts.flatMap (splitPaths R)).flatten = parts.flatten := by
  induction parts with
  | nil => rfl
  | cons p parts ih => simp [List.flatMap_cons, List.flatten_append, splitPaths_flatten, ih]

lemma splitAll_edges {V : Type*} (T : Sym2 V → Bool) (parts : List (List V)) :
    listedEdges (parts.flatMap (splitPaths (fun a b => T s(a,b)))) =
      (listedEdges parts).filter T := by
  induction parts with
  | nil => rfl
  | cons p parts ih =>
    simp only [List.flatMap_cons, listedEdges, List.flatMap_append, List.filter_append] at ih ⊢
    rw [ih]
    exact congrArg (· ++ _) (splitPaths_edges T p)

lemma paths_subgraph {V : Type*} {q : ℕ} {G : SimpleGraph V} (hG : Paths q G)
    (t : Set (Sym2 V)) (ht : t ⊆ G.edgeSet) :
    Paths q (SimpleGraph.fromEdgeSet t) := by
  classical
  obtain ⟨parts, hnd, hc, hq, hadj⟩ := hG
  have hE : G = listedGraph parts := by
    ext u v
    exact (hadj u v).trans (listedGraph_adj hnd u v).symm
  let T : Sym2 V → Bool := fun e => decide (e ∈ t)
  let R : V → V → Bool := fun a b => T s(a,b)
  let parts' := parts.flatMap (splitPaths R)
  have hflat : parts'.flatten = parts.flatten := splitAll_flatten R parts
  have hnd' : parts'.flatten.Nodup := hflat ▸ hnd
  have hgraph : SimpleGraph.fromEdgeSet t = listedGraph parts' := by
    have hes : listedEdges parts' = (listedEdges parts).filter T := splitAll_edges T parts
    ext u v
    simp only [listedGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_setOf_eq, hes,
      List.mem_filter, T, decide_eq_true_eq]
    constructor
    · rintro ⟨he, hn⟩
      have hg := ht he
      rw [hE] at hg
      exact ⟨⟨hg.1, he⟩, hn⟩
    · rintro ⟨⟨_, he⟩, hn⟩
      exact ⟨he, hn⟩
  rw [hgraph]
  refine ⟨parts', hnd', (fun v => hflat ▸ hc v), ?_, listedGraph_adj hnd'⟩
  intro p hp
  obtain ⟨l, hl, hpl⟩ := List.mem_flatMap.mp hp
  have hs := (List.sublist_flatten_of_mem hpl).length_le
  rw [splitPaths_flatten] at hs
  exact hs.trans (hq l hl)

open scoped Classical in
def partScore {V C : Type*} [Fintype V] [Fintype C]
    (f : (V → C) → ℚ) (r : V → V → Prop) : ℚ :=
  relationScore f r Eq

lemma properExpansion {V C : Type*} [Fintype V] [Fintype C]
    (f : (V → C) → ℚ) (G : SimpleGraph V) [Fintype G.edgeSet] :
    properScore f G = ∑ t ∈ G.edgeFinset.powerset, (-1 : ℚ)^t.card *
      partScore f (SimpleGraph.fromEdgeSet (t : Set (Sym2 V))).Adj :=
  scoreExpansion f G

lemma pathMono_zero {V : Type*} [Fintype V] {q budget : ℕ} (f : (V → Fin q) → ℚ)
    (h : ∀ G : SimpleGraph V, Paths q G → G.edgeSet.ncard ≤ budget → properScore f G = 0)
    (G : SimpleGraph V) (hG : Paths q G) (he : G.edgeSet.ncard ≤ budget) :
    partScore f G.Adj = 0 := by
  classical
  generalize hm : G.edgeSet.ncard = m at *
  induction m using Nat.strong_induction_on generalizing G with
  | ind m ih =>
    have h0 := h G hG (hm ▸ he)
    rw [properExpansion, Finset.sum_eq_single G.edgeFinset] at h0
    · rw [SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (by norm_num))
    · intro t ht hne
      have hts := Finset.mem_powerset.mp ht
      have htc := Finset.card_lt_card (ssubset_of_subset_of_ne hts hne)
      have hEc : G.edgeFinset.card = m := by
        rw [SimpleGraph.edgeFinset, Set.toFinset_card, ← Nat.card_eq_fintype_card]
        exact hm
      rw [hEc] at htc
      let H := SimpleGraph.fromEdgeSet (t : Set (Sym2 V))
      have hH : Paths q H :=
        paths_subgraph hG t (by simpa [← SimpleGraph.coe_edgeFinset] using hts)
      have hHe : H.edgeSet.ncard = t.card := by
        rw [subgraphEdgeFinset G t hts, Set.ncard_coe_finset]
      rw [ih t.card htc H hH hHe (htc.le.trans he), mul_zero]
    · simp

lemma partScore_congr {V C : Type*} [Fintype V] [Fintype C]
    (f : (V → C) → ℚ) {r s : V → V → Prop}
    (h : ∀ x : V → C, (∀ u v, r u v → x u = x v) ↔ ∀ u v, s u v → x u = x v) :
    partScore f r = partScore f s := by
  classical
  unfold partScore relationScore
  exact Finset.sum_congr rfl fun x _ => if_congr (h x) rfl rfl

lemma reachColors {V C : Type*} (G : SimpleGraph V) (x : V → C) :
    (∀ u v, G.Adj u v → x u = x v) ↔ (∀ u v, G.Reachable u v → x u = x v) := by
  constructor
  · intro h u v hv
    rw [G.reachable_iff_reflTransGen] at hv
    induction hv with
    | refl => rfl
    | tail _ he ih => exact ih.trans (h _ _ he)
  · intro h u v hv
    exact h u v hv.reachable

open scoped Classical in
def relationSize {V : Type*} [Fintype V] (r : Setoid V) : ℕ :=
  ((univ : Finset (V × V)).filter fun p => r.r p.1 p.2).card

open Equiv Equiv.Perm in
open scoped Classical in
lemma splitPartition {V : Type*} [Fintype V] {q : ℕ} (hq : 2 ≤ q+1)
    (f : (V → Fin q) → ℚ) (r : Setoid V) (a : V)
    (g : V → Fin (q+1)) (p : Fin (q+1) → V)
    (hp : ∀ i, r.r (p i) a) (hgp : ∀ i, g (p i) = i)
    (hsmall : ∀ s : Setoid V, relationSize s < relationSize r → partScore f s.r = 0) :
    partScore f r.r = 0 := by
  classical
  let T (σ : Perm (Fin (q+1))) : Setoid V :=
    ⟨fun u v => r.r u v ∧ (r.r u a → σ.SameCycle (g u) (g v)),
      fun u => ⟨r.iseqv.refl u, fun _ => SameCycle.rfl⟩,
      fun h => ⟨r.iseqv.symm h.1, fun hh => (h.2 (r.iseqv.trans h.1 hh)).symm⟩,
      fun h₁ h₂ => ⟨r.iseqv.trans h₁.1 h₂.1, fun hh =>
        (h₁.2 hh).trans (h₂.2 (r.iseqv.trans (r.iseqv.symm h₁.1) hh))⟩⟩
  have hlt (σ : Perm (Fin (q+1))) (hσ : ¬ (σ.IsCycle ∧ σ.support = univ)) :
      relationSize (T σ) < relationSize r := by
    have hno : ∃ i j, ¬ σ.SameCycle i j := by
      by_contra! hh
      have hmove (i : Fin (q+1)) : σ i ≠ i := by
        intro hi
        let j : Fin (q+1) := if i = 0 then ⟨1, by omega⟩ else 0
        have hne : i ≠ j := by
          dsimp [j]
          split
          · rename_i hi0
            intro hj
            subst i
            exact Nat.zero_ne_one (congrArg Fin.val hj)
          · assumption
        exact hne ((hh i j).eq_of_left hi)
      apply hσ
      refine ⟨⟨0, hmove 0, fun {i} _ => hh 0 i⟩, ?_⟩
      exact Finset.eq_univ_of_forall (fun i => mem_support.mpr (hmove i))
    obtain ⟨i, j, hij⟩ := hno
    unfold relationSize
    apply Finset.card_lt_card
    apply ssubset_of_subset_of_ne
    · intro uv huv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp huv).2.1⟩
    · intro he
      have hr : (p i,p j) ∈ univ.filter (fun z : V × V => r.r z.1 z.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.iseqv.trans (hp i) (r.iseqv.symm (hp j))⟩
      rw [← he] at hr
      have hc := (Finset.mem_filter.mp hr).2.2 (hp i)
      exact hij (by simpa only [hgp] using hc)
  let guard (x : V → Fin q) : Prop :=
    ∀ u v, r.r u v → (r.r u a → g u = g v) → x u = x v
  let w (x : V → Fin q) : ℚ := if guard x then f x else 0
  have hlink (x : V → Fin q) (hx : guard x) (u : V) (hu : r.r u a) :
      x u = x (p (g u)) :=
    hx _ _ (r.iseqv.trans hu (r.iseqv.symm (hp _))) (fun _ => (hgp _).symm)
  have hguard (σ : Perm (Fin (q+1))) (x : V → Fin q)
      (hx : ∀ u v, (T σ).r u v → x u = x v) : guard x :=
    fun u v h uv => hx u v ⟨h, fun ha => (uv ha).sameCycle σ⟩
  have hsel (σ : Perm (Fin (q+1))) (x : V → Fin q) :
      (∀ u v, (T σ).r u v → x u = x v) ↔
        guard x ∧ ∀ i, x (p (σ i)) = x (p i) := by
    constructor
    · intro hx
      refine ⟨hguard σ x hx, fun i => hx _ _ ⟨r.iseqv.trans (hp _) (r.iseqv.symm (hp _)), ?_⟩⟩
      intro _
      simp only [hgp]
      exact (SameCycle.refl σ i).apply_left
    · rintro ⟨hx, hσ⟩ u v ⟨huv, hcy⟩
      by_cases hu : r.r u a
      · have hv := r.iseqv.trans (r.iseqv.symm huv) hu
        obtain ⟨k, _, hk⟩ := (hcy hu).exists_pow_eq'
        have hind (l : ℕ) : x (p ((σ ^ l) (g u))) = x (p (g u)) := by
          induction l with
          | zero => rfl
          | succ l ih => rw [pow_succ', Equiv.Perm.mul_apply, hσ, ih]
        rw [hlink x hx u hu, hlink x hx v hv, ← hk, hind]
      · exact hx u v huv (fun hn => (hu hn).elim)
  have hall (x : V → Fin q) :
      (∀ u v, r.r u v → x u = x v) ↔ guard x ∧ ∀ i j, x (p i) = x (p j) := by
    constructor
    · intro hx
      exact ⟨fun u v huv _ => hx u v huv,
        fun i j => hx _ _ (r.iseqv.trans (hp i) (r.iseqv.symm (hp j)))⟩
    · rintro ⟨hx, hp'⟩ u v huv
      by_cases hu : r.r u a
      · rw [hlink x hx u hu, hlink x hx v (r.iseqv.trans (r.iseqv.symm huv) hu)]
        exact hp' _ _
      · exact hx u v huv (fun hn => (hu hn).elim)
  have hsum (P : (V → Fin q) → Prop) [DecidablePred P] (s : Setoid V)
      (hs : ∀ x, (∀ u v, s.r u v → x u = x v) ↔ guard x ∧ P x) :
      (∑ x, if P x then w x else 0) = partScore f s.r := by
    unfold partScore relationScore
    apply Finset.sum_congr rfl
    intro x _
    by_cases hg : guard x <;> by_cases hP : P x <;> simp [hs x, hg, hP, w]
  have hd := determinantReduction hq (fun x i => x (p i)) w (by
    intro σ hσ
    rw [hsum _ (T σ) (hsel σ), hsmall _ (hlt σ hσ)])
  refine (hsum _ r hall).symm.trans ?_
  convert hd using 1

lemma partitionZero {n q e : ℕ} (hq : 2 ≤ q) (he : n-(n+q-1)/q ≤ e)
    (f : (Fin n → Fin q) → ℚ)
    (h : ∀ G : SimpleGraph (Fin n), Paths q G → G.edgeSet.ncard ≤ e → properScore f G = 0)
    (r : Setoid (Fin n)) : partScore f r.r = 0 := by
  classical
  have hpos : 0 < q := by omega
  have haux (m : ℕ) : ∀ r : Setoid (Fin n), relationSize r = m → partScore f r.r = 0 := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro r hr
      let B := Quotient r
      letI : Fintype B := Fintype.ofFinite B
      let b : Fin n → B := Quotient.mk r
      have hb : Function.Surjective b := Quotient.mk_surjective
      have hb_eq (u v : Fin n) : b u = b v ↔ r.r u v := Quotient.eq
      by_cases hsize : ∀ j : B, (univ.filter fun v => b v = j).card ≤ q
      · have htot : n ≤ Fintype.card B * q := by
          calc
            n = ∑ v : Fin n, (1 : ℕ) := by simp
            _ = ∑ j, ∑ v ∈ univ.filter (fun v => b v = j), (1 : ℕ) :=
              (Finset.sum_fiberwise univ b (fun _ => (1 : ℕ))).symm
            _ ≤ ∑ _j : B, q := Finset.sum_le_sum (fun j _ => by simpa using hsize j)
            _ = _ := by simp
        have hk : (n+q-1)/q ≤ Fintype.card B := by
          by_contra! hlt
          rw [Nat.lt_div_iff_mul_lt hpos] at hlt
          have hs : n+q-1-(q-1) = n := by omega
          rw [hs] at hlt
          exact (not_lt_of_ge htot) hlt
        let G := listedGraph (fiberLists b)
        have hEc : G.edgeSet.ncard + Fintype.card B = n := by
          simpa only [Fintype.card_fin] using fiberGraphEdges b hb
        have hle : G.edgeSet.ncard ≤ e := by omega
        have hzero := pathMono_zero f h G (fiberGraphPaths b q hsize) hle
        rw [← hzero]
        apply partScore_congr
        intro x
        simpa only [hb_eq] using (fiberLists_eqColor b x).symm
      · obtain ⟨j, hj⟩ := not_forall.mp hsize
        obtain ⟨a, rfl⟩ := hb j
        let S := univ.filter fun v => b v = b a
        have hs : Fintype.card (Fin (q+1)) ≤ Fintype.card S := by
          rw [Fintype.card_fin, Fintype.card_coe]
          exact Nat.succ_le_of_lt (Nat.lt_of_not_ge hj)
        obtain ⟨pick⟩ := Function.Embedding.nonempty_of_card_le hs
        obtain ⟨label, hl⟩ := pick.injective.hasLeftInverse
        let p (i : Fin (q+1)) : Fin n := (pick i).val
        let g (v : Fin n) : Fin (q+1) := if hv : v ∈ S then label ⟨v,hv⟩ else 0
        have hp (i : Fin (q+1)) : r.r (p i) a := (hb_eq _ _).mp
          (Finset.mem_filter.mp (pick i).property).2
        have hgp (i : Fin (q+1)) : g (p i) = i := by
          simpa [g, p, (pick i).property] using hl i
        apply splitPartition (by omega) f r a g p hp hgp
        intro s hs'
        exact ih (relationSize s) (hr ▸ hs') s rfl
  exact haux _ r rfl

lemma properZero {n q e : ℕ} (hq : 2 ≤ q) (he : n-(n+q-1)/q ≤ e)
    (f : (Fin n → Fin q) → ℚ)
    (h : ∀ G : SimpleGraph (Fin n), Paths q G → G.edgeSet.ncard ≤ e → properScore f G = 0)
    (G : SimpleGraph (Fin n)) : properScore f G = 0 := by
  classical
  rw [properExpansion]
  apply Finset.sum_eq_zero
  intro t _
  let H := SimpleGraph.fromEdgeSet (t : Set (Sym2 (Fin n)))
  have hs : partScore f H.Adj = partScore f H.Reachable := partScore_congr f (reachColors H)
  change (-1 : ℚ) ^ t.card * partScore f H.Adj = 0
  have hpart : partScore f H.Reachable = 0 := partitionZero hq he f h H.reachableSetoid
  rw [hs, hpart, mul_zero]

lemma postedScore {n q : ℕ} (f : (Fin n → Fin q) → ℚ) (G : SimpleGraph (Fin n)) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ((univ : Finset (Fin n → Fin q)).filter
      (fun x => ∀ u v, G.Adj u v → x u ≠ x v)).sum f = properScore f G := by
  classical
  rw [Finset.sum_filter]
  unfold properScore relationScore
  apply Finset.sum_congr rfl
  intro x _
  split <;> simp_all

lemma result {n q : ℕ} (hq : 2 ≤ q) :
    let k := (n+q-1)/q
    let b := n-k
    (∀ e : ℕ, (∀ f : (Fin n → Fin q) → ℚ,
      (∀ G : SimpleGraph (Fin n), Paths q G → G.edgeSet.ncard ≤ e → properScore f G = 0) →
      ∀ G : SimpleGraph (Fin n), properScore f G = 0) ↔ b ≤ e) ∧
    ∃ f : (Fin n → Fin q) → ℚ,
      (∀ G : SimpleGraph (Fin n), G.edgeSet.ncard < b → properScore f G = 0) ∧
      ∃ P : SimpleGraph (Fin n), Paths q P ∧ P.edgeSet.ncard = b ∧
        properScore f P = (-1 : ℚ)^b * (q : ℚ)^k := by
  dsimp only
  have hpos : 0 < q := Nat.lt_of_lt_of_le Nat.zero_lt_two hq
  have hw := witnessResult (n := n) hpos
  refine ⟨fun e => ⟨?_, ?_⟩, hw⟩
  · intro he
    by_contra! hlt
    obtain ⟨f, hf, P, _, _, hs⟩ := hw
    have hz := he f (fun G _ hG => hf G (hG.trans_lt hlt)) P
    rw [hs] at hz
    exact (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (pow_ne_zero _ (by exact_mod_cast hpos.ne'))) hz
  · intro he f hf G
    exact properZero hq he f hf G

end
end PEqualNP.Outside.L_lib_3238

theorem PEqualNP.Outside.L_lib_3238 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ (n q : Nat), 0 < n → 2 ≤ q →
      let V := Fin n
      let W := V → Fin q
      let blocks := (n+q-1)/q
      let budget := n-blocks
      let edges := fun (G : SimpleGraph V) =>
        ((Finset.univ : Finset (V × V)).filter
          (fun uv => uv.1.val < uv.2.val ∧ G.Adj uv.1 uv.2)).card
      let score := fun (f : W → ℚ) (G : SimpleGraph V) =>
        ((Finset.univ : Finset W).filter (fun x => ∀ u v, G.Adj u v → x u ≠ x v)).sum f
      let paths := fun (G : SimpleGraph V) =>
        ∃ parts : List (List V), parts.flatten.Nodup ∧
          (∀ u : V, u ∈ parts.flatten) ∧ (∀ p ∈ parts, p.length ≤ q) ∧
          ∀ u v, G.Adj u v ↔ ∃ p ∈ parts,
            (u,v) ∈ p.zip p.tail ∨ (v,u) ∈ p.zip p.tail
      (∀ e : Nat, (∀ f : W → ℚ,
        (∀ G : SimpleGraph V, paths G → edges G ≤ e → score f G = 0) →
          ∀ G : SimpleGraph V, score f G = 0) ↔ budget ≤ e) ∧
      ∃ f : W → ℚ, (∀ G : SimpleGraph V, edges G < budget → score f G = 0) ∧
        ∃ P : SimpleGraph V, paths P ∧ edges P = budget ∧
          score f P = (-1 : ℚ)^budget * (q : ℚ)^blocks := by
  intro n q _ hq
  dsimp only
  simp only [PEqualNP.Outside.L_lib_3238.orderedEdges, PEqualNP.Outside.L_lib_3238.postedScore]
  exact PEqualNP.Outside.L_lib_3238.result hq

