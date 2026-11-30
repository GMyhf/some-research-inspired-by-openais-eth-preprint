import Paper7.CircuitLanguagePairSplit
import Paper7.CircuitLanguageCounterChoice

/-! Original-pair length and both unary fields of the compressed
description. Bounded fields stop at the exact description boundary
before they could consume any candidate-witness bit as syntax. -/
namespace Paper7.CircuitLanguages.Preparation.UnaryFields
open Relativized Counter WordSimulation.MultiTape

inductive Role where | pairLength | padding | digitWidth
  deriving DecidableEq
def dst : Role→Fin 10 | .pairLength => 1 | .padding => 0 | .digitWidth => 2
def limited (g : Role) := decide (g≠.pairLength)
def left (g : Role) (i : Fin 10) := limited g && decide (i=1)
def available (g : Role) (sn : Snap 10) := sn.present && (!(limited g) || !(sn.zero 1))
def changes (g : Role) (count : Bool) (i : Fin 10) : Move :=
  if count ∧ i=dst g then .right else if left g i then .left else .stay

def code (g : Role) : Code 10 3 := ⟨0,1,fun pc sn =>
  if pc≠0 then .stop else if available g sn then
    if sn.value then .move ⟨0,.right,changes g true,none⟩
    else .move ⟨1,.right,changes g false,none⟩
  else .move ⟨2,.stay,fun i => if i=3 then .right else .stay,none⟩⟩

def labels (g : Role) (r : Fin 10→ℕ) (k used : ℕ) : Fin 10→ℕ :=
  fun i => if i=dst g then r i+k else if left g i then r i-used else r i

def record (pos : ℕ) (r : Fin 10→ℕ) (out : Word) : Data 10 := ⟨pos,r,out⟩

theorem live (g : Role) (r : Fin 10→ℕ) (k : ℕ) (h : g≠.pairLength → k<r 1) :
    (!(limited g) || !decide (labels g r k k 1=0))=true := by
  cases g <;> simp [limited,labels,dst,left] at h ⊢ <;> omega

theorem one (g : Role) (l tail out : Word) (r : Fin 10→ℕ) (k : ℕ) (A : Word→Bool)
    (within : g≠.pairLength → k<r 1) (b : Bool) :
    tick (code g) (Fields.word (l++b::tail)) A ((record l.length (labels g r k k) out).atPC 0)=
      (record (l.length+1) (labels g r (k+b.toNat) (k+1)) out).atPC (if b then 0 else 1) := by
  have h := Tagged.at_first l tail b
  have guard := live g r k within
  simp only [tick,code,record,Data.atPC,snapshot,ne_eq,not_true_eq_false,if_false,available,h,
    Bool.true_and,guard,if_true]
  cases b <;> simp [edit,Move.int,Move.code,displacement,emit]
  all_goals funext i;cases g <;> fin_cases i <;> simp +decide [changes,labels,Move.nat,Nat.sub_sub,Nat.add_assoc]

theorem prefixRun (g : Role) (l tail out : Word) (r : Fin 10→ℕ) (k d : ℕ) (A : Word→Bool)
    (enough : g≠.pairLength→k+d≤r 1) :
    steps (code g) (Fields.word (l++(List.replicate d true++tail))) A
      ((record l.length (labels g r k k) out).atPC 0) d=
      (record (l.length+d) (labels g r (k+d) (k+d)) out).atPC 0 := by
  induction d generalizing l k with
  | zero => simp [steps]
  | succ d ih =>
    let t := List.replicate d true++tail
    change steps _ (Fields.word (l++true::t)) A _ (d+1)=_
    rw [Nat.add_comm d 1,add_steps]
    simp only [steps]
    rw [one g l t out r k A (fun h => by have q:=enough h;omega) true]
    have more := ih (l++[true]) (k+1) (fun h=>by have q:=enough h;omega)
    simpa only [t,List.length_append,List.length_singleton,List.append_assoc,List.singleton_append,Bool.toNat_true,
      if_true,Nat.add_assoc,Nat.add_comm 1 d] using more

theorem untouched (g : Role) (r : Fin 10→ℕ) : labels g r 0 0=r := by
  funext i
  by_cases h : i=dst g <;> by_cases l : left g i <;> simp [labels,h,l]

theorem parsed (g : Role) (l tail out : Word) (r : Fin 10→ℕ) (d : ℕ) (A : Word→Bool)
    (fits : g≠.pairLength → d<r 1) :
    let x := Fields.word (l++(Fields.unary d++tail))
    Ends (code g) x A (record l.length r out) (record (l.length+d+1) (labels g r d (d+1)) out) 1 (d+1) := by
  let seen := l++List.replicate d true
  let x := Fields.word (l++(Fields.unary d++tail))
  have pre := prefixRun g l (false::tail) out r 0 d A (fun h=>by have q:=fits h;omega)
  have mid : steps (code g) x A ((record l.length r out).atPC 0) d=
      (record seen.length (labels g r d d) out).atPC 0 := by
    simpa [x,seen,Fields.unary,List.append_assoc,untouched] using pre
  have last := one g seen tail out r d A fits false
  refine ⟨d+1,le_rfl,?_,rfl⟩
  · change tick (code g) x A (steps (code g) x A ((record l.length r out).atPC 0) d)=_
    rw [mid]
    simpa [x,seen,Fields.unary,List.append_assoc] using last

theorem missing (g : Role) (x : ReductionLanguages.Input) (r : Fin 10→ℕ) (pos : ℕ) (out : Word)
    (none : available g (snapshot x ((record pos r out).atPC (0:Fin 3)))=false) (A : Word→Bool) :
    Ends (code g) x A (record pos r out)
      (record pos (fun i => if i=3 then r i+1 else r i) out) 2 1 := by
  refine ⟨1,le_rfl,?_,rfl⟩
  change tick (code g) x A ((record pos r out).atPC 0)=_
  simp only [tick,code,record,Data.atPC] at none ⊢
  rw [if_neg (not_not_intro rfl),none]
  simp [edit,Move.int,Move.code,displacement,emit]
  funext i
  by_cases eq : i=3 <;> simp [eq,Move.nat]

end Paper7.CircuitLanguages.Preparation.UnaryFields
#print axioms Paper7.CircuitLanguages.Preparation.UnaryFields.parsed
#print axioms Paper7.CircuitLanguages.Preparation.UnaryFields.missing
