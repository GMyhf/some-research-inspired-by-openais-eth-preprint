import Paper7.NativeScheduleMembershipWitness
import Paper7.NativeScheduleMembershipDependence

/-! General succinct-DAG membership. The countercertificate checks all
allowed positions on the actual mask, evaluates the same supplied shared
DAG twice, and compares its two output bits on ordinary machines. -/
noncomputable section
namespace Paper7.NativeScheduleMembership.Physical
open CircuitLanguages.Preparation NativeRecognition NativeDfsControl NativeDfsControl.Files
attribute [local irreducible] Prints
open AtomicProgram AtomicCarry AtomicHistory FinitePrecision

def bad (u : Candidate) : Bool :=
  (⟨u.1.n,u.1.visible,probe u false,probe u true⟩ : Job).result &&
  ((given u false).result != (given u true).result)

theorem checked_witness : Prints querySource (fun u=>[bad u]) := by
  let s := querySource
  let left := fun u : Candidate=>(given u false).result
  let right := fun u : Candidate=>(given u true).result
  let job := fun u : Candidate=>(⟨u.1.n,u.1.visible,probe u false,probe u true⟩ : Job)
  have mask : Prints s (fun u=>u.1.mask) := (copy s).first.first
  have chk := (mask.both ((assignments false).append (assignments true))).then_ (low_agreement.reindex job)
  have a : Prints s (fun u=>[left u]) := measured_value false
  have b : Prints s (fun u=>[right u]) := measured_value true
  have no : Prints s (fun u=>[!(right u)]) :=
    (b.then_ (substitute _ (fun q=>[!q]))).congr (by intro u;simp)
  have diff : Prints s (fun u=>[left u != right u]) :=
    (NativeDfsLeaf.MaskFile.choose a no b).congr (fun u=>by cases left u <;> cases right u <;> rfl)
  apply (NativeDfsLeaf.MaskFile.choose chk diff (constant s [false])).congr
  intro u
  change (if (job u).result then [left u != right u] else [false])=[(job u).result && (left u != right u)]
  cases (job u).result <;> rfl

theorem pair_witness (q : Question) :
    ¬q.depends ↔ ∃y,bad ⟨q,y⟩=true := by
  classical
  constructor
  · intro fails
    simp only [Question.depends,not_forall] at fails
    obtain ⟨a,b,agrees,diff⟩ := fails
    use packTwo q a b
    simp only [bad,Job.result,given,BoolJob.result,first_probe,second_probe]
    simp [agrees,diff]
  · rintro ⟨y,h⟩ yes
    simp only [bad,Bool.and_eq_true] at h
    obtain ⟨agrees,diff⟩ := h
    have same := yes (probe ⟨q,y⟩ false) (probe ⟨q,y⟩ true) (of_decide_eq_true agrees)
    change (_ != _)=true at diff
    exact (bne_iff_ne.mp diff) same

theorem supplied_upper : Upper Question.file Question.depends :=
  certificates 2 1 bad checked_witness pair_witness

section Native
variable {I : Type} [DecidableEq I] {w : I→ℕ}
def portCube (e : Fin n≃Bit w) (x : Fin n→Bool) : Cube w :=
  (Finset.univ.filter (fun j=>x j=true)).map e.toEmbedding
def portWord (e : Fin n≃Bit w) (x : Cube w) (j : Fin n) := decide (e j∈x)

theorem read_cube (e : Fin n≃Bit w) (x : Fin n→Bool) : portWord e (portCube e x)=x := by
  funext j;simp [portWord,portCube]

theorem same_low (e : Fin n≃Bit w) (A c : ℕ) (x y : Cube w) :
    allowed (fun j=>decide (idx (e j)<A+max 1 c)) (portWord e x) (portWord e y) ↔
    low_ A c x=low_ A c y := by
  constructor
  · intro yes
    ext b
    obtain ⟨j,rfl⟩ := e.surjective b
    simp only [low_,Finset.mem_filter]
    by_cases ok : idx (e j)<A+max 1 c
    · have s := yes j (decide_eq_true ok)
      simpa only [and_iff_left ok,portWord,decide_eq_decide] using s
    · simp [ok]
  · intro same j ok
    have yes := of_decide_eq_true ok
    have h := Finset.ext_iff.mp same (e j)
    simpa only [low_,Finset.mem_filter,and_iff_left yes,portWord,decide_eq_decide] using h

def originalValue (q : Question) (e : Fin q.n≃Bit w) (x : Cube w) : FinitePrecision.Word 1 :=
  NativeBoolean.bit (CountCompiler.BooleanDAG.eval q.n q.ops (portWord e x))

theorem original_membership [Fintype I] (q : Question) (e : Fin q.n≃Bit w) (L : List ℕ) (c : ℕ)
    (port_names : ∀j,q.visible j=decide (idx (e j)<L.sum+max 1 c)) :
    Build w c Set.univ L 1 (originalValue q e) ↔ q.depends := by
  have visibility := funext port_names
  rw [one_bit]
  constructor
  · intro native a b eq
    have same : low_ L.sum c (portCube e a)=low_ L.sum c (portCube e b) := by
      apply (same_low e ..).mp
      rwa [←visibility,read_cube,read_cube]
    have out := native _ _ same
    simp only [originalValue,read_cube] at out
    generalize CountCompiler.BooleanDAG.eval q.n q.ops a=u at *
    generalize CountCompiler.BooleanDAG.eval q.n q.ops b=v at *
    cases u <;> cases v <;> revert out <;> decide
  · intro dep x y low
    apply congrArg NativeBoolean.bit
    apply dep
    rw [visibility]
    exact (same_low e ..).mpr low
end Native
end Paper7.NativeScheduleMembership.Physical
