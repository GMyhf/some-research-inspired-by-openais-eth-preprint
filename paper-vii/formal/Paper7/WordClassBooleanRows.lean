import Paper7.WordClassBanks
import Paper7.WordMultiTapeCanonicalBlock

/-! Rebind a physical ordered Boolean record file into shared native instructions.
Repeated destinations, input aliases and reads before a first write use the
latest earlier binding, exactly as in the independent record-machine semantics. -/

namespace Paper7.WordClass

open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.Interpreter

def opcodeTruth (r : Row) : BitStream.Tape :=
  [truth r.lut false false,truth r.lut false true,truth r.lut true false,truth r.lut true true]

theorem truth_table (r : Row) (a b : Bool) : selection (opcodeTruth r) a b=truth r.lut a b := by
  cases a <;> cases b <;> rfl

def truthRow (r : Row) (l h : ℕ) : OpRow := ⟨1,1,1,opcodeTruth r,[l],[h]⟩

def readBank (s : Values) (j : ℕ) := s.data[ref s.slots j s.nonempty]

theorem read_inside (s : Values) (j : ℕ) (hj : j<s.slots) :
    readBank s j=s.data[j] := by simp [readBank,ref,hj]

theorem append_truth (P : ℕ) (s : Values) (r : Row) (l h : ℕ) :
    let v := executeRow P s (truthRow r l h)
    v.slots=s.slots+1 ∧ (∀j,j<s.slots → readBank v j=readBank s j) ∧
      readBank v s.slots=truth r.lut (readBank s l) (readBank s h) := by
  have old (j : Fin s.slots) :
      readBank (executeRow P s (truthRow r l h)) (Fin.castAdd 1 j).val=s.data[j] := by
    rw [read_inside _ _ (Fin.castAdd 1 j).isLt]
    change (Vector.ofFn (Fin.addCases (fun i : Fin s.slots=>s.data[i]) _))[(Fin.castAdd 1 j).val]=_
    simp only [Vector.getElem_ofFn,Fin.eta]
    exact @Fin.addCases_left s.slots 1 (fun _=>Bool) (fun i=>s.data[i]) _ j
  have new_ :
      readBank (executeRow P s (truthRow r l h)) (Fin.natAdd s.slots (0:Fin 1)).val=
        truth r.lut (readBank s l) (readBank s h) := by
    rw [read_inside _ _ (Fin.natAdd s.slots (0:Fin 1)).isLt]
    change (Vector.ofFn (Fin.addCases (fun i : Fin s.slots=>s.data[i]) _))[(Fin.natAdd s.slots (0:Fin 1)).val]=_
    simp only [Vector.getElem_ofFn,Fin.eta]
    rw [Fin.addCases_right]
    exact truth_table r _ _
  refine ⟨rfl,?_,new_⟩
  intro j hj
  rw [read_inside s j hj]
  exact old ⟨j,hj⟩

/-- Each pair lists a physical address followed by its newest register number. -/
abbrev Names := List (ℕ×ℕ)

def latest (initial : ℕ→ℕ) : Names→ℕ→ℕ
  | [],i=>initial i
  | (addr,name)::rest,i=>if i=addr then name else latest initial rest i

def fromRows (base : ℕ→ℕ) : ℕ→Names→List Row→List OpRow×Names
  | _,ns,[] => ([],ns)
  | k,ns,r::rs =>
    let pair := fromRows base (k+1) ((r.dst,k)::ns) rs
    (truthRow r (latest base ns r.first) (latest base ns r.second)::pair.1,pair.2)

theorem row_count (base : ℕ→ℕ) (k : ℕ) (ns : Names) (rs : List Row) :
    (fromRows base k ns rs).1.length=rs.length := by
  induction rs generalizing k ns with
  | nil => rfl
  | cons r rs ih => simp only [fromRows,List.length_cons,ih]

def Represents (base : ℕ→ℕ) (ns : Names) (s : Values) (m : ℤ→Bool) : Prop :=
  ∀i : ℕ, latest base ns i<s.slots ∧ readBank s (latest base ns i)=m (i : ℤ)

theorem rows_correct (P : ℕ) (base : ℕ→ℕ) (rs : List Row) (ns : Names) (v : Values) (m : ℤ→Bool)
    (h : Represents base ns v m) :
    let pair:=fromRows base v.slots ns rs
    Represents base pair.2 (evaluateRows P pair.1 v) (rows 0 m rs) := by
  induction rs generalizing ns v m with
  | nil => exact h
  | cons r rs ih =>
    let l:=latest base ns r.first
    let rgt:=latest base ns r.second
    let s:=executeRow P v (truthRow r l rgt)
    let ns' : Names := (r.dst,v.slots)::ns
    obtain ⟨len,older,fresh⟩:=append_truth P v r l rgt
    have equiv : Represents base ns' s (writeRow 0 m r) := by
      intro i
      by_cases hit:i=r.dst
      · subst i
        simp [ns',latest]
        refine ⟨by change _<v.slots+1;omega,?_⟩
        change readBank (executeRow _ _ _) _=_
        rw [fresh,Flat.last_write]
        exact congrArg₂ (truth r.lut) (h r.first).2 (h r.second).2
      · simp only [ns',latest,if_neg hit]
        have at_:=h i
        exact ⟨at_.1.trans (by change _<v.slots+1;omega),
          (older _ at_.1).trans (at_.2.trans (Flat.other_write m r i hit).symm)⟩
    exact ih ns' s (writeRow 0 m r) equiv

end Paper7.WordClass
#print axioms Paper7.WordClass.rows_correct
