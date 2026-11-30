import NativeRowSigns
import NativeDispatcher

/-! Dynamic row tags from the signed bare CNF and the binary combined
vertex field. The certificate determines order within blocks, not the
block boundaries. No opaque tag fields are read from the input. -/
noncomputable section
namespace Paper7.DiagonalCompose.RowSelector
open NativeDfsControl.Files NativeValueOracle WordClass.Physical
open NativeValueOracle.CNFPad (Job raw)
open OrdinaryMenuProbe.SpinPredicates

def copies (a : Job) : Nat := a.n+PermissionDiagonalOrder.total a.F
def leftSize (a : Job) : Nat := copies a+(a.m+copies a)
def right (a : Job) (v : Nat) : Bool := decide (leftSize a≤v)
def clause (a : Job) (v : Nat) : Bool := decide (copies a≤v ∧ v<leftSize a)
def original (a : Job) (v : Nat) : Bool := decide (copies a≤v ∧ v<copies a+a.m)
def activity (a : Job) (v : Nat) : Bool := if right a v then decide (leftSize a<v) else clause a v

theorem copies_from {A : Type} (src : A→List Bool) (j : A→Job)
    (input : Prints src (fun a=>raw (j a)))
    (bounded : ∀a,(j a).n≤(raw (j a)).length) :
    Num src (fun a=>copies (j a)) := by
  let bytes := fun a=>(raw (j a)).length
  have front := input.then_ (NativeValueOracle.CNFPad.variables_binary.reindex j)
  have vars := LocalBranches.measured_name src (fun a=>(j a).b) (fun a=>(j a).n)
    bytes front input.length_
    (fun a=>Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (NativeValueOracle.CNFPad.old_range (j a))) bounded
  have occurrences := input.then_ (LocalBranches.occurrence_tally.reindex j)
  apply (vars.append occurrences).congr
  intro a
  exact (List.replicate_add ..).symm

theorem measured_tags {A : Type} (src : A→List Bool) (j : A→Job) (v : A→Nat)
    (input : Prints src (fun a=>raw (j a))) (idx : Num src v)
    (bounded : ∀a,(j a).n≤(raw (j a)).length) :
    Flag src (fun a=>right (j a) (v a)) ∧
    Flag src (fun a=>activity (j a) (v a)) ∧
    Flag src (fun a=>original (j a) (v a)) := by
  let c := fun a=>copies (j a)
  let l := fun a=>leftSize (j a)
  have cp : Num src c := copies_from src j input bounded
  have m := input.then_ (NativeValueOracle.CNFPad.count_file.reindex j)
  have cc : Num src (fun a=>c a+(j a).m) :=
    (cp.append m).congr (fun _=>(List.replicate_add ..).symm)
  have left : Num src l := by
    apply (cp.append (m.append cp)).congr
    intro a
    simp only [l,leftSize,tally,c,Function.comp_apply,←List.replicate_add]
  have below {x y : A→Nat} (u : Num src x) (w : Num src y) :
      Flag src (fun a=>decide (x a<y a)) :=
    Capped.totalize (MainUniform.Numbers.lt_ u.computes w.computes)
  have atMost {x y : A→Nat} (u : Num src x) (w : Num src y) :
      Flag src (fun a=>decide (x a≤y a)) := by
    apply (invert (below w u)).congr
    intro a
    change [!(decide (y a < x a))] = [decide (x a ≤ y a)]
    simp only [← decide_not, Nat.not_lt]
  have both {x y : A→Bool} (u : Flag src x) (w : Flag src y) :
      Flag src (fun a=>x a && y a) := by
    apply (NativeDfsLeaf.MaskFile.choose u w (constant src [false])).congr
    intro a
    cases hx : x a <;> simp [hx]
  have side : Flag src (fun a=>right (j a) (v a)) := atMost left idx
  have clause_ : Flag src (fun a=>clause (j a) (v a)) := by
    apply (both (atMost cp idx) (below idx left)).congr
    intro a
    simp [clause,c,l]
  refine ⟨side,?_,?_⟩
  · apply (NativeDfsLeaf.MaskFile.choose side (below left idx) clause_).congr
    intro a
    cases hr : right (j a) (v a) <;> simp [activity,hr,l]
  · apply (both (atMost cp idx) (below idx cc)).congr
    intro a
    simp [original,c]

theorem from_named_bytes {A : Type} (j : A→Job) (cert ports : A→List Bool)
    (w v : A→Nat)
    (small : ∀a,(j a).n≤(raw (j a)).length)
    (fits : ∀a,v a<2^w a)
    (size_ : ∀a,v a≤8*(raw (j a)).length)
    : let name := fun a=>CircuitEncoding.Code.field (w a) (v a)
      let src := fun a=>LocalDescriptor.request (raw (j a)) (cert a) (name a) (ports a)
      Flag src (fun a=>right (j a) (v a)) ∧
      Flag src (fun a=>activity (j a) (v a)) ∧
      Flag src (fun a=>original (j a) (v a)) := by
  let name := fun a=>CircuitEncoding.Code.field (w a) (v a)
  let src := fun a=>LocalDescriptor.request (raw (j a)) (cert a) (name a) (ports a)
  have all_ := LocalDescriptor.physical_separation (fun a=>raw (j a)) cert name ports
  have raw_ : Prints src (fun a=>raw (j a)) := all_.first
  have id : Prints src name := all_.second.second.first
  have measure : Num src (fun a=>8*(raw (j a)).length) := by
    apply Capped.totalize (MainUniform.Numbers.mul (MainUniform.Numbers.const src 8) raw_.length_.computes)
  have unary : Num src v := LocalBranches.measured_name src w v _ id measure fits size_
  exact measured_tags src j v raw_ unary small

def signList (j : Job) (v : Nat) : List Bool :=
  if h : original j v=true then
    let q : Fin j.m := ⟨v-copies j,by
      have h' : copies j≤v ∧ v<copies j+j.m := of_decide_eq_true h
      omega⟩
    j.F[q].map Prod.snd
  else [false,true]

theorem signs_from {A : Type} (src : A→List Bool) (j : A→Job) (w v : A→Nat)
    (input : Prints src (fun a=>raw (j a)))
    (named : Prints src (fun a=>CircuitEncoding.Code.field (w a) (v a)))
    (tag : Flag src (fun a=>original (j a) (v a)))
    (small : ∀a,(j a).n≤(raw (j a)).length) (fits : ∀a,v a<2^w a) :
    Prints src (fun a=>signList (j a) (v a)) := by
  apply chooseOn src _ (fun a=>original (j a) (v a)) tag
  · let B := {a : A // original (j a) (v a)=true}
    have loc (a : B) : copies (j a.1)≤v a.1 ∧ v a.1<copies (j a.1)+(j a.1).m :=
      of_decide_eq_true a.property
    let r : B→NativeValueOracle.CNFPad.Row := fun a=>
      ⟨j a.1,⟨v a.1-copies (j a.1),by have h:=loc a;omega⟩⟩
    have idx (a : B) : (j a.1).n+PermissionDiagonalOrder.total (j a.1).F+(r a).2.val=v a.1 := by
      have h:=loc a
      change copies (j a.1)+(v a.1-copies (j a.1))=v a.1
      omega
    have cap (a : B) : v a.1≤3*(raw (j a.1)).length := by
      have h:=loc a
      have A_:=small a.1
      have len := PermissionIndexedFile.length (j a.1).F
      change (raw (j a.1)).length =
        3*(j a.1).b+1+(j a.1).m+
        PermissionDiagonalOrder.total (j a.1).F*((j a.1).b+2) at len
      have fee : PermissionDiagonalOrder.total (j a.1).F ≤
          PermissionDiagonalOrder.total (j a.1).F*((j a.1).b+2) :=
        Nat.le_mul_of_pos_right _ (by omega)
      unfold copies at h
      omega
    have ans := LocalBranches.original_clause_request (src∘Subtype.val) r (w∘Subtype.val)
      (input.reindex Subtype.val)
      ((named.reindex Subtype.val).congr (fun a=>congrArg (CircuitEncoding.Code.field (w a.1)) (idx a).symm))
      (fun a=>small a.1) (fun a=>by rw [idx a];exact fits a.1)
      (fun a=>by rw [idx a];exact cap a)
    apply ans.congr
    intro a
    simp [signList,a.property,r]
  · apply (constant _ [false,true]).congr
    intro a
    simp [signList,a.property]

theorem variable_tag (j : Job) (v : Nat) (inRow : v<copies j) :
    right j v=false ∧ activity j v=false := by
  have L : v<leftSize j:=by unfold leftSize; omega
  simp [right,activity,clause,Nat.not_le.mpr inRow,Nat.not_le.mpr L]

theorem isolated_tag (j : Job) :
    right j (leftSize j)=true ∧ activity j (leftSize j)=false := by
  simp [right,activity]

theorem ordered_matrix_tag (j : Job) (i : Nat) :
    right j (leftSize j+1+i)=true ∧ activity j (leftSize j+1+i)=true := by
  have h : leftSize j<leftSize j+1+i := by omega
  simp [right,activity,h,Nat.le_of_lt h]

#print axioms copies_from
#print axioms measured_tags
#print axioms from_named_bytes
#print axioms signs_from
#print axioms variable_tag
#print axioms isolated_tag
#print axioms ordered_matrix_tag
end Paper7.DiagonalCompose.RowSelector
