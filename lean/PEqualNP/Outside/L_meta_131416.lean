import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.L_meta_131416

-- Support and classification adapted from lean/PEqualNP/Outside/V_meta_124932__k14.lean
-- at db3da1f22ca83d95f688860a1065c093ba9fbd59 (Apache-2.0).
-- The gate-count and omitted-column argument below replaces the donor search.
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
def pushBool (vs : List Bool) (g : Gate) := vs++[g.op.eval (g.inputs.map fun i => vs.getD i false)]
def cost (g : Gate) : ℕ := match g.op with | .not => 1 | _ => 0
def tally (gs : List Gate) : ℕ := (gs.map cost).sum
lemma tally_eq (D : Circuit) : tally D.gates=PEqualNP.NotBracket.notCount D := by
  unfold tally PEqualNP.NotBracket.notCount
  induction D.gates with
  | nil => rfl
  | cons g gs ih => cases e:g.op <;> simp [cost,ih,e] <;> omega

def argsOf (g : Gate) : List ℕ := match g.op with | .not => g.inputs.take 1 | _ => g.inputs
def fee (g : Gate) : ℕ := match g.op with | .not => 0 | _ => 1
def binaryCount (C : Circuit) : ℕ := (C.gates.map fee).sum

def before (n : ℕ) (g : Gate) (w : Finset ℕ) : Finset ℕ :=
  if n∈w then w.erase n ∪ (argsOf g).toFinset else w
def backwards : ℕ → List Gate → Finset ℕ → Finset ℕ
  | _,[],w => w
  | n,g::gs,w => before n g (backwards (n+1) gs w)
def support (n : ℕ) (C : Circuit) := backwards n C.gates {C.output}

lemma fee_tally (C : Circuit) : binaryCount C+PEqualNP.NotBracket.notCount C=C.size := by
  rw [←tally_eq]
  unfold binaryCount tally Circuit.size
  induction C.gates with
  | nil => rfl
  | cons g gs ih => cases hg:g.op <;> simp [fee,cost,hg] <;> omega

lemma snoc_other {α : Type} (l : List α) (x d : α) {j : ℕ} (h : j≠l.length) :
    (l++[x]).getD j d=l.getD j d := by
  by_cases lt : j < l.length
  · exact List.getD_append _ _ _ _ lt
  · rw [List.getD_eq_default _ _ (by simp;omega),List.getD_eq_default _ _ (by omega)]

def Preserves (R : Bool → Bool → Prop) (g : Gate) : Prop :=
  ∀f h : ℕ→Bool, (∀i∈argsOf g,R (f i) (h i)) → R (g.op.eval (g.inputs.map f)) (g.op.eval (g.inputs.map h))

lemma preserves_eq (g : Gate) : Preserves Eq g := by
  intro f h yes
  by_cases hn:g.op=.not
  · cases hi:g.inputs with
    | nil => simp [hi]
    | cons a l =>
      have e:=yes a (by simp [argsOf,hn,hi])
      simp [hn,hi,GateOp.eval,e]
  · have eq : g.inputs.map f=g.inputs.map h := List.map_congr_left (fun i hi => yes i (by
        cases op:g.op <;> simp_all [argsOf]))
    rw [eq]

lemma step_compare (R : Bool→Bool→Prop) (g : Gate) (w : Finset ℕ) (u v : List Bool)
    (same : u.length=v.length) (rule : Preserves R g)
    (rel : ∀i∈before u.length g w,R (u.getD i false) (v.getD i false)) :
    ∀i∈w,R ((pushBool u g).getD i false) ((pushBool v g).getD i false) := by
  intro i hi
  by_cases isNew:i=u.length
  · subst i
    have hv : v.length∈w := same ▸ hi
    have a : (pushBool u g).getD u.length false=g.op.eval (g.inputs.map fun i => u.getD i false) := by simp [pushBool]
    have b : (pushBool v g).getD u.length false=g.op.eval (g.inputs.map fun i => v.getD i false) := by rw [same];simp [pushBool]
    rw [a,b]
    apply rule
    intro j hj
    exact rel j (by simp only [before,ite_eq_left hi];exact Finset.mem_union_right _ (List.mem_toFinset.mpr hj))
  · have ne : i≠v.length := fun e => isNew (e.trans same.symm)
    change R ((_++[_]).getD i false) ((_++[_]).getD i false)
    rw [snoc_other _ _ _ isNew,snoc_other _ _ _ ne]
    apply rel
    by_cases hit:u.length∈w
    · exact (by rw [before,ite_eq_left hit];exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨isNew,hi⟩))
    · simpa [before,hit] using hi

lemma cone_compare (R : Bool→Bool→Prop) (gs : List Gate) (w : Finset ℕ) (u v : List Bool)
    (sz : u.length=v.length) (rules : ∀g∈gs,Preserves R g)
    (rel : ∀i∈backwards u.length gs w,R (u.getD i false) (v.getD i false)) :
    ∀i∈w,R ((gs.foldl pushBool u).getD i false) ((gs.foldl pushBool v).getD i false) := by
  induction gs generalizing u v with
  | nil => exact rel
  | cons g gs ih =>
    have next : (pushBool u g).length=u.length+1 := by simp [pushBool]
    apply ih (pushBool u g) (pushBool v g) (by simp [pushBool,sz]) (fun t ht => rules t (by simp [ht]))
    rw [next]
    exact step_compare R g _ u v sz (rules g (by simp)) rel

lemma eval_compare (R : Bool→Bool→Prop) (C : Circuit) (n : ℕ) (u v : List Bool)
    (hu : u.length=n) (hv : v.length=n) (rules : ∀g∈C.gates,Preserves R g)
    (rel : ∀i∈support n C,R (u.getD i false) (v.getD i false)) : R (C.eval u) (C.eval v) := by
  exact cone_compare R C.gates {C.output} u v (hu.trans hv.symm) rules (hu.symm ▸ rel) _ (by simp)

def graph (i j : Fin 6) := (15987642219 : ℕ).testBit (6*i.val+j.val)
def rowType : Fin 6 → ℕ := ![43,61,0,60,56,14]
def colType : Fin 6 → ℕ := ![3,33,42,59,26,27]
def rowMask : Fin 7 → ℕ := ![0,1,2,4,8,16,32]
def colMask : Fin 7 → ℕ := ![0,1,2,4,8,16,32]
abbrev inClass (r : Fin 7) (c : Fin 7) (i : Fin 12) : Prop :=
  if i.val<6 then (rowMask r).testBit i.val=false else (colMask c).testBit (i.val-6)=false
lemma readsEither (C : Circuit) (rep : Represents graph C) (a b : Fin 6 × Fin 6) (i j : ℕ)
    (diff : graph a.1 a.2 ≠ graph b.1 b.2)
    (equal : ∀ k : Fin 12, k.val≠i → k.val≠j →
      (oneEach a.1 a.2).getD k.val false=(oneEach b.1 b.2).getD k.val false) :
    i∈support 12 C ∨ j∈support 12 C := by
  classical
  by_contra! absent
  apply diff
  rw [←rep a.1 a.2,←rep b.1 b.2]
  have la : (oneEach a.1 a.2).length=12 := by simp [oneEach]
  have lb : (oneEach b.1 b.2).length=12 := by simp [oneEach]
  apply eval_compare Eq C 12 _ _ la lb (fun g _ => preserves_eq g)
  intro k hk
  by_cases lt : k<12
  · exact equal ⟨k,lt⟩ (fun e => absent.1 (e ▸ hk)) (fun e => absent.2 (e ▸ hk))
  · rw [List.getD_eq_default _ _ (by omega),List.getD_eq_default _ _ (by omega)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rowOptions : ∀ b : Fin 6 → Bool,(∀ i j,rowType i≠rowType j → b i=true ∨ b j=true) →
    ∃ r : Fin 7,∀ i,b i=true ↔ (rowMask r).testBit i.val=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma colOptions : ∀ b : Fin 6 → Bool,(∀ i j,colType i≠colType j → b i=true ∨ b j=true) →
    ∃ c : Fin 7,∀ i,b i=true ↔ (colMask c).testBit i.val=false := by decide +kernel

lemma classify (C : Circuit) (rep : Represents graph C) :
    ∃ (r : Fin 7) (c : Fin 7),∀ i : Fin 12,i.val∈support 12 C ↔ inClass r c i := by
  classical
  have dr : ∀ i j : Fin 6,rowType i≠rowType j → ∃ k : Fin 6,graph i k≠graph j k := by decide +kernel
  have dc : ∀ i j : Fin 6,colType i≠colType j → ∃ k : Fin 6,graph k i≠graph k j := by decide +kernel
  have er : ∀ i j c : Fin 6,∀ k : Fin 12,k.val≠i.val → k.val≠j.val →
      (oneEach i c).getD k.val false=(oneEach j c).getD k.val false := by decide +kernel
  have ec : ∀ i j r : Fin 6,∀ k : Fin 12,k.val≠6+i.val → k.val≠6+j.val →
      (oneEach r i).getD k.val false=(oneEach r j).getD k.val false := by decide +kernel
  obtain ⟨r,rows⟩:=rowOptions (fun i=>decide (i.val∈support 12 C)) (by
    intro i j ne;obtain ⟨k,d⟩:=dr i j ne
    simpa only [decide_eq_true_eq] using readsEither C rep (i,k) (j,k) i.val j.val d (er i j k))
  obtain ⟨c,cols⟩:=colOptions (fun i=>decide (6+i.val∈support 12 C)) (by
    intro i j ne;obtain ⟨k,d⟩:=dc i j ne
    simpa only [decide_eq_true_eq] using readsEither C rep (k,i) (k,j) (6+i.val) (6+j.val) d (ec i j k))
  refine ⟨r,c,?_⟩;intro i
  by_cases h:i.val<6
  · simpa only [inClass,ite_eq_left h,decide_eq_true_eq] using rows ⟨i.val,h⟩
  · let j : Fin 6:=⟨i.val-6,by have:=i.isLt;omega⟩
    have ix : 6+j.val=i.val:=by change 6+(i.val-6)=i.val;omega
    have test:=cols j
    simpa only [inClass,ite_eq_right h,decide_eq_true_eq,ix,j] using test

lemma before_card (n : ℕ) (g : Gate) (s : Finset ℕ) (h : g.inputs.length ≤ 2) :
    (before n g s).card ≤ s.card + fee g := by
  by_cases hm : n ∈ s
  · have ha := List.toFinset_card_le (l := argsOf g)
    have hu := Finset.card_union_le (s.erase n) (argsOf g).toFinset
    have he := Finset.card_erase_add_one hm
    rw [before, ite_eq_left hm]
    cases hg : g.op <;> simp [argsOf, fee, hg] at ha hu ⊢ <;> omega
  · simp [before, hm]

lemma backwards_card (gs : List Gate) (n : ℕ) (s : Finset ℕ)
    (h : ∀ g ∈ gs, g.inputs.length ≤ 2) :
    (backwards n gs s).card ≤ s.card + (gs.map fee).sum := by
  induction gs generalizing n with
  | nil => simp [backwards]
  | cons g gs ih =>
    have h₀ := before_card n g (backwards (n+1) gs s) (h g (by simp))
    have h₁ := ih (n+1) (fun a ha => h a (by simp [ha]))
    simp only [backwards, List.map_cons, List.sum_cons]
    omega

lemma not_positive (gs : List Gate) (g : Gate) (hg : g ∈ gs) (hn : g.op = .not) :
    0 < tally gs := by
  induction gs with
  | nil => simp at hg
  | cons a gs ih =>
    simp only [List.mem_cons] at hg
    simp only [tally, List.map_cons, List.sum_cons]
    rcases hg with rfl | hm
    · simp [cost, hn]
    · have ht := ih hm
      unfold tally at ht
      omega

lemma bool_top (b : Bool) : true ≤ b → b = true := by
  cases b <;> decide

lemma preserves_le (g : Gate) (op : g.op = .and ∨ g.op = .or) : Preserves LE.le g := by
  intro f h rel
  rcases op with e | e
  · simp only [e, GateOp.eval]
    by_cases hf : (g.inputs.map f).all id = true
    · have hh : (g.inputs.map h).all id = true := by
        simp only [List.all_eq_true, List.mem_map, id_eq] at hf ⊢
        rintro _ ⟨i, hi, rfl⟩
        have hi₀ := rel i (by simpa [argsOf, e] using hi)
        have hi₁ := hf _ ⟨i, hi, rfl⟩
        rw [hi₁] at hi₀
        exact bool_top _ hi₀
      simp [hf, hh]
    · simp [Bool.eq_false_iff.mpr hf]
  · simp only [e, GateOp.eval]
    by_cases hf : (g.inputs.map f).any id = true
    · have hh : (g.inputs.map h).any id = true := by
        simp only [List.any_eq_true, List.mem_map, id_eq] at hf ⊢
        obtain ⟨_, ⟨i, hi, rfl⟩, hi₁⟩ := hf
        have hi₀ := rel i (by simpa [argsOf, e] using hi)
        rw [hi₁] at hi₀
        exact ⟨h i, ⟨i, hi, rfl⟩, bool_top _ hi₀⟩
      simp [hf, hh]
    · simp [Bool.eq_false_iff.mpr hf]

lemma column_obstruction (C : Circuit) (mono : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or)
    (rep : Represents graph C) (j : Fin 6) : 6+j.val ∈ support 12 C := by
  have bad : ∀ j : Fin 6, ∃ i k : Fin 6, graph i j = true ∧ graph i k = false := by decide +kernel
  have cmp : ∀ i j k : Fin 6, ∀ p : Fin 12, p.val ≠ 6+j.val →
      (oneEach i j).getD p.val false ≤ (oneEach i k).getD p.val false := by decide +kernel
  obtain ⟨i, k, hj, hk⟩ := bad j
  by_contra missing
  have le : C.eval (oneEach i j) ≤ C.eval (oneEach i k) := by
    apply eval_compare LE.le C 12 _ _ (by simp [oneEach]) (by simp [oneEach])
      (fun g hg => preserves_le g (mono g hg))
    intro p hp
    by_cases lt : p < 12
    · exact cmp i j k ⟨p, lt⟩ (fun e => missing (e ▸ hp))
    · rw [List.getD_eq_default _ _ (by simpa [oneEach] using Nat.le_of_not_lt lt),
          List.getD_eq_default _ _ (by simpa [oneEach] using Nat.le_of_not_lt lt)]
  rw [rep i j, rep i k, hj, hk] at le
  exact (by decide : ¬ (true ≤ false)) le

lemma inClass_count (C : Circuit) (r c : Fin 7)
    (cls : ∀ i : Fin 12, i.val ∈ support 12 C ↔ inClass r c i) :
    ((Finset.univ.filter (inClass r c)).card : ℕ) ≤ (support 12 C).card := by
  classical
  let s := Finset.univ.filter (inClass r c)
  have sub : s.image Fin.val ⊆ support 12 C := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact (cls i).mpr (Finset.mem_filter.mp hi).2
  rw [← Finset.card_image_of_injective s Fin.val_injective]
  exact Finset.card_le_card sub

def columnIndex (j : Fin 6) : Fin 12 := ⟨6+j.val, by have := j.isLt; omega⟩

lemma class_count_min : ∀ r c : Fin 7, 10 ≤ (Finset.univ.filter (inClass r c)).card := by
  decide +kernel

lemma class_count_full : ∀ r c : Fin 7, (∀ j : Fin 6, inClass r c (columnIndex j)) →
    11 ≤ (Finset.univ.filter (inClass r c)).card := by
  decide +kernel

lemma result (C : Circuit) (fan : FanInTwo C) (rep : Represents graph C) : 10 ≤ C.size := by
  classical
  by_contra! small
  obtain ⟨r, c, cls⟩ := classify C rep
  have count := inClass_count C r c cls
  have hi := backwards_card C.gates 12 {C.output} (fun g hg => (fan g hg).2)
  change (support 12 C).card ≤ _ at hi
  simp only [Finset.card_singleton] at hi
  change (support 12 C).card ≤ 1 + binaryCount C at hi
  have paid := fee_tally C
  have lower := class_count_min r c
  have zero : PEqualNP.NotBracket.notCount C = 0 := by omega
  have mono : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or := by
    intro g hg
    have ops := (fan g hg).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ops
    rcases ops with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · have pos := not_positive C.gates g hg h
      rw [tally_eq C, zero] at pos
      omega
  have full := class_count_full r c (fun j => (cls (columnIndex j)).mp (column_obstruction C mono rep j))
  omega

end PEqualNP.Outside.L_meta_131416

theorem PEqualNP.Outside.L_meta_131416 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 15987642219 (6 * i.val + j.val)) C →
  10 ≤ C.size) :=
  fun C fan _ rep => PEqualNP.Outside.L_meta_131416.result C fan rep
