import Paper7.WordClassPhysicalBits

/-! The divisor valuation is discovered from the ordinary input tape. Each
candidate loss is checked against all lower digits. Only that candidate
contributes to the solvability or quotient output, and every high digit
above the surviving precision is cleared. -/
noncomputable section
namespace Paper7.WordClass.Physical
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation WordSimulation.Division
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 800000

def clear (x:WordSimulation.Word w) (v:Fin w) := decide (∀h:Fin v.val,x (low v h)=false)
def first (x:WordSimulation.Word w) (v:Fin w) := x v && clear x v

theorem first_iff (x:WordSimulation.Word w) (v:Fin w) : first x v=true ↔ x v=true ∧ clearBelow x v := by
  simp [first,clear,clearBelow]

theorem logarithm {α:Type} {s:α→W} {w:α→ℕ} (size_:Num s w) : Num s (fun a=>Nat.clog 2 (w a)) := by
  let test:=fun a=>decide (0<w a)
  have check:=Capped.totalize (MainUniform.Numbers.lt_ (constant s (tally 0)).computes size_.computes)
  apply chooseOn s _ test check
  · exact NativePublicNumbers.logarithm_from _ _ (fun p=>of_decide_eq_true p.property) (size_.reindex Subtype.val)
  · apply (constant _ (tally 0)).congr
    intro p
    have z:w p.1=0:=Nat.eq_zero_of_not_pos (of_decide_eq_false p.property)
    change tally 0=tally (Nat.clog 2 (w p.1))
    rw [z,Nat.clog_zero_right]

theorem digit {α:Type} {s:α→W} {w:α→ℕ} {x:(a:α)→WordSimulation.Word (w a)}
    (x_:Prints s (fun a=>List.ofFn (x a))) (v:(a:α)→Fin (w a)) (index:Num s (fun a=>(v a).val)) :
    Flag s (fun a=>x a (v a)) := by
  apply (at_bit x_ index).congr
  intro a
  simp

theorem clear_file {α:Type} {s:α→W} {w:α→ℕ} {x:(a:α)→WordSimulation.Word (w a)}
    (x_:Prints s (fun a=>List.ofFn (x a))) (v:(a:α)→Fin (w a)) (index:Num s (fun a=>(v a).val)) :
    Flag s (fun a=>clear (x a) (v a)) := by
  let src:=indexed s (fun a=>(v a).val)
  have data:= (copy src).first.then_ (x_.reindex Sigma.fst)
  have j:Num src (fun p=>p.2.val):=(copy src).second
  have read_:=digit data (fun p=>low (v p.1) p.2) j
  have neg:=lut (fun b _=>!b) read_ read_
  apply (all (f:=fun a j=>!x a (low (v a) j)) index neg).congr
  intro a;simp [clear]

theorem first_file {α:Type} {s:α→W} {w:α→ℕ} {x:(a:α)→WordSimulation.Word (w a)}
    (x_:Prints s (fun a=>List.ofFn (x a))) (v:(a:α)→Fin (w a)) (index:Num s (fun a=>(v a).val)) :
    Flag s (fun a=>first (x a) (v a)) := lut (· && ·) (digit x_ v index) (clear_file x_ v index)

theorem quotient_file {α:Type} {s:α→W} {w:α→ℕ} {x y:(a:α)→BitVec (w a)} {v:α→ℕ}
    (X:WordFP s w x) (Y:WordFP s w y) (size_:Num s w) (which:Num s v) :
    WordFP s w (fun a=>quotientValue (x a) (y a) (v a)) :=
  binary_ring s w _ _ .mul (shift X which) (newton_file (shift Y which) (logarithm size_))

def valid (a d:WordSimulation.Word w) := decide (∃v,first d v=true ∧ clear a v=true)
def surviving (a d:WordSimulation.Word w) (j:Fin w) := decide (∃v,first d v=true ∧
  v.val+j.val<w ∧ (quotientValue (bitWord a) (bitWord d) v.val).getLsbD j=true)

def divided (a d:WordSimulation.Word w) : ResultPort w→Bool
  | .valid=>valid a d
  | .loss v=>first d v
  | .value j=>surviving a d j

theorem divided_value (a d:WordSimulation.Word w) : divided a d=Extra.divisionValue a d := by
  classical
  unfold Extra.divisionValue
  dsimp only
  split
  next present=>
    let S:=Finset.univ.filter (fun i=>d i=true)
    let v:=S.min' present
    have hv:d v=true ∧ clearBelow d v := by
      refine ⟨(Finset.mem_filter.mp (Finset.min'_mem S present)).2,?_⟩
      intro i
      apply Bool.eq_false_iff.mpr
      intro yes
      have h:low v i ∈ S:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,yes⟩
      have le:=Finset.min'_le S _ h
      exact (Nat.not_le_of_lt i.isLt) (show v.val ≤ i.val from le)
    have only (j:Fin w) : first d j=true ↔ j=v := ⟨fun h=>first_unique ((first_iff ..).mp h) hv,
      fun h=>h.symm ▸ (first_iff ..).mpr hv⟩
    funext i
    cases i with
    | valid=>simp [divided,valid,only,clear,v,S]
    | loss j=>exact Bool.eq_iff_iff.mpr (by simpa [divided] using only j)
    | value j=>simp [divided,surviving,only,v,S]
  next empty=>
    have no (j:Fin w) : first d j=false:=Bool.eq_false_iff.mpr (fun yes=>empty
      ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,((first_iff ..).mp yes).1⟩⟩)
    funext i
    cases i <;> simp [divided,valid,surviving,no]

end Paper7.WordClass.Physical
#print axioms Paper7.WordClass.Physical.quotient_file
#print axioms Paper7.WordClass.Physical.divided_value
