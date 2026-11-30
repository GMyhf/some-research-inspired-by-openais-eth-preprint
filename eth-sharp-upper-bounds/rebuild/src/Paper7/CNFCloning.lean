import Paper7.DefinitionalCNF
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Fin

/-! One fresh copy per literal occurrence, linked with the original variable
by a directed implication cycle. Unused original variables are retained. -/

namespace Paper7.CNFCloning

open DefinitionalCNF
open scoped BigOperators

variable {V : Type} [Fintype V]

abbrev Position (F : CNF V) := (c : Fin F.length) × Fin (F[c].length)

def owner (F : CNF V) (p : Position F) : V := F[p.1][p.2].1

abbrev Fiber (F : CNF V) (v : V) := {p : Position F // owner F p=v}

noncomputable instance fiberFintype (F : CNF V) (v : V) : Fintype (Fiber F v) := Fintype.ofFinite _

noncomputable def count (F : CNF V) (v : V) := Fintype.card (Fiber F v)

abbrev Clone (F : CNF V) := (v : V) × Fin (count F v+1)

noncomputable def root (F : CNF V) (v : V) : Clone F := ⟨v,0⟩

noncomputable def copy (F : CNF V) (p : Position F) : Clone F :=
  ⟨owner F p,(Fintype.equivFin (Fiber F (owner F p)) ⟨p,rfl⟩).succ⟩

noncomputable def decode (F : CNF V) (c : Clone F) : V ⊕ Position F :=
  Fin.cases (.inl c.1) (fun j => .inr ((Fintype.equivFin (Fiber F c.1)).symm j).val) c.2

omit [Fintype V] in
theorem decode_root (F : CNF V) (v : V) : decode F (root F v)=.inl v := rfl

omit [Fintype V] in
theorem decode_copy (F : CNF V) (p : Position F) : decode F (copy F p)=.inr p := by
  simp [decode,copy]

omit [Fintype V] in
theorem encode_decode (F : CNF V) (c : Clone F) :
    (decode F c).elim (root F) (copy F)=c := by
  rcases c with ⟨v,j⟩
  refine Fin.cases ?_ (fun k => ?_) j
  · rfl
  · change copy F ((Fintype.equivFin (Fiber F v)).symm k).val=⟨v,k.succ⟩
    generalize he : (Fintype.equivFin (Fiber F v)).symm k=p
    have hk : Fintype.equivFin (Fiber F v) p=k := by rw [← he]; simp
    rcases p with ⟨p,hp⟩
    subst v
    simp only [copy]
    congr 1
    exact congrArg Fin.succ hk

noncomputable def cloneEquiv (F : CNF V) : V ⊕ Position F ≃ Clone F where
  toFun := Sum.elim (root F) (copy F)
  invFun := decode F
  left_inv a := by cases a with
    | inl v => exact decode_root F v
    | inr p => exact decode_copy F p
  right_inv := encode_decode F

omit [Fintype V] in
theorem copy_injective (F : CNF V) : Function.Injective (copy F) := by
  intro a b h
  have he := congrArg (decode F) h
  simpa only [decode_copy,Sum.inr.injEq] using he

theorem clone_card (F : CNF V) :
    Fintype.card (Clone F)=Fintype.card V+(F.map List.length).sum := by
  rw [← Fintype.card_congr (cloneEquiv F),Fintype.card_sum]
  congr 1
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [← List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map F List.length)

noncomputable def next (F : CNF V) : Equiv.Perm (Clone F) :=
  Equiv.sigmaCongrRight (fun v => finRotate (count F v+1))

noncomputable def source (F : CNF V) : CNF (Clone F) :=
  List.ofFn (fun c : Fin F.length =>
    List.ofFn (fun j : Fin (F[c].length) => (copy F ⟨c,j⟩,F[c][j].2)))

noncomputable def cycle (F : CNF V) : CNF (Clone F) :=
  List.ofFn (fun k : Fin (Fintype.card (Clone F)) =>
    let c := (Fintype.equivFin (Clone F)).symm k
    [(c,false),(next F c,true)])

noncomputable def encode (F : CNF V) : CNF (Clone F) := source F++cycle F

theorem cycle_holds (F : CNF V) (x : Clone F → Bool) :
    Holds (cycle F) x ↔ ∀ c, x c=true → x (next F c)=true := by
  classical
  simp only [cycle,Holds,List.mem_ofFn,forall_exists_index,forall_apply_eq_imp_iff,
    clauseValue,List.any_cons,List.any_nil,Bool.or_false,literalValue,Bool.false_eq_true,
    if_false,if_true]
  constructor
  · intro h c hc
    have hh := h (Fintype.equivFin (Clone F) c)
    simpa [hc] using hh
  · intro h k
    let c := (Fintype.equivFin (Clone F)).symm k
    cases hc : x c
    · simp [c] at hc
      simp
    · have hh := h c hc
      simp [c,hh]

theorem cycle_constant (F : CNF V) (x : Clone F → Bool) (hx : Holds (cycle F) x) :
    ∀ c, x c=x (root F c.1) := by
  classical
  have himp := (cycle_holds F x).mp hx
  have hle (c : Clone F) : (x c).toNat≤(x (next F c)).toNat := by
    cases hc : x c
    · simp
    · simp [himp c hc]
  have hsum : (∑ c, (x c).toNat)=(∑ c, (x (next F c)).toNat) := by
    exact (Equiv.sum_comp (next F) (fun c => (x c).toNat)).symm
  have he (c : Clone F) : x c=x (next F c) := by
    have hnat := (Finset.sum_eq_sum_iff_of_le (fun c _ => hle c)).mp hsum c (Finset.mem_univ _)
    cases h1 : x c <;> cases h2 : x (next F c) <;> simp_all
  rintro ⟨v,k⟩
  induction k using Fin.induction with
  | zero => rfl
  | succ k ih =>
    have hn : next F ⟨v,k.castSucc⟩=⟨v,k.succ⟩ := by
      change (⟨v,finRotate (count F v+1) k.castSucc⟩ : Clone F)=_
      exact congrArg (fun j => (⟨v,j⟩ : Clone F)) (finRotate_of_lt k.isLt)
    have hh := he ⟨v,k.castSucc⟩
    rw [hn] at hh
    exact hh.symm.trans ih

theorem constant_cycle (F : CNF V) (x : V → Bool) : Holds (cycle F) (fun c => x c.1) := by
  rw [cycle_holds]
  intro c hc
  exact hc

omit [Fintype V] in
theorem erase_source (F : CNF V) : rename (fun c : Clone F => c.1) (source F)=F := by
  simp [rename,source,List.map_ofFn,copy,owner,Function.comp_def]

omit [Fintype V] in
theorem source_holds (F : CNF V) (x : V → Bool) :
    Holds (source F) (fun c => x c.1) ↔ Holds F x := by
  simpa only [erase_source,Function.comp_def] using
    (holds_rename (fun c : Clone F => c.1) (source F) x).symm

theorem encode_characterization (F : CNF V) (y : Clone F → Bool) :
    Holds (encode F) y ↔
      y=(fun c => y (root F c.1)) ∧ Holds F (fun v => y (root F v)) := by
  rw [encode,holds_append]
  constructor
  · rintro ⟨hs,hc⟩
    have he := funext (cycle_constant F y hc)
    refine ⟨he,?_⟩
    apply (source_holds F _).mp
    convert hs using 1
    exact he.symm
  · rintro ⟨he,hs⟩
    rw [he]
    exact ⟨(source_holds F _).mpr hs,constant_cycle F (fun v => y (root F v))⟩

noncomputable def solutionEquiv (F : CNF V) :
    {y : Clone F → Bool // Holds (encode F) y} ≃ {x : V → Bool // Holds F x} where
  toFun y := ⟨fun v => y.val (root F v),(encode_characterization F y.val).mp y.property |>.2⟩
  invFun x := ⟨fun c => x.val c.1,(encode_characterization F _).mpr
    ⟨rfl,x.property⟩⟩
  left_inv y := by
    apply Subtype.ext
    exact ((encode_characterization F y.val).mp y.property).1.symm
  right_inv x := rfl

theorem parsimonious (F : CNF V) :
    Nat.card {y : Clone F → Bool // Holds (encode F) y}=
      Nat.card {x : V → Bool // Holds F x} := Nat.card_congr (solutionEquiv F)

theorem encode_size (F : CNF V) :
    (encode F).length=F.length+Fintype.card V+(F.map List.length).sum := by
  simp only [encode,List.length_append,source,cycle,List.length_ofFn]
  rw [clone_card]
  omega

theorem encode_width (F : CNF V) (hF : ∀ c∈F, c.length≤3) :
    ∀ c∈encode F, c.length≤3 := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
    simpa using hF F[j] (List.getElem_mem _)
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
    simp

#print axioms clone_card
#print axioms cycle_constant
#print axioms source_holds
#print axioms encode_characterization
#print axioms parsimonious
#print axioms encode_size
#print axioms encode_width

end Paper7.CNFCloning
