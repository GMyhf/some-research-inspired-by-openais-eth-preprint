import Paper7.CircuitLanguagePaddingShape

/-! The source decoder accepts exactly the calculated height and an
all-zero suffix. The retained prefix has the original finite tuple
representation, even at length zero. -/
namespace Paper7.CircuitLanguages.Preparation.Padded
open Relativized ReductionLanguages
def front (k : ℕ) (x : Input) := (Fields.bits x).take (Padding.originalLength k x.1)
def tail (k : ℕ) (x : Input) := (Fields.bits x).drop (Padding.originalLength k x.1)
def discrepancy (k : ℕ) (x : Input) := Padding.height k (Padding.originalLength k x.1)-x.1+(tail k x).count true

theorem join_ (k : ℕ) (x : Input) : front k x++tail k x=Fields.bits x:=List.take_append_drop ..
theorem front_length (k : ℕ) (x : Input) : (front k x).length=Padding.originalLength k x.1 := by
  rw [front,List.length_take,show (Fields.bits x).length=x.1 from List.length_ofFn,Nat.min_eq_left (Padding.low_le ..)]
theorem raw_front (k : ℕ) (x : Input) :
    Fields.bits ⟨Padding.originalLength k x.1,Padding.firstBits k x⟩=front k x := by
  apply List.ext_getElem
  · simp only [Fields.bits,List.length_ofFn,front_length]
  · intro i hi hj
    simp only [Fields.bits,List.getElem_ofFn,front,List.getElem_take,Padding.firstBits]

theorem suffix_iff (k : ℕ) (x : Input) :
    (tail k x).count true=0 ↔ x.2=Padding.extend (Padding.firstBits k x) x.1 := by
  let m:=Padding.originalLength k x.1
  let w:=Fields.bits x
  have nw : w.length=x.1:=List.length_ofFn
  have ok : m≤x.1:=Padding.low_le k x.1
  have len : (tail k x).length=x.1-m:=by rw [tail,List.length_drop,show (Fields.bits x).length=x.1 from nw]
  rw [List.count_eq_zero]
  constructor
  · intro none
    funext i
    by_cases less : i.val<m
    · simp [Padding.extend,show i.val<Padding.originalLength k x.1 from less,Padding.firstBits]
    · have d : i.val-m<(tail k x).length:=by rw [len];have:=i.isLt;omega
      have mem:=List.getElem_mem (l:=tail k x) (n:=i.val-m) d
      have eq : (tail k x)[i.val-m]=x.2 i:=by
        simp only [tail,List.getElem_drop]
        simp only [Fields.bits,List.getElem_ofFn]
        exact congrArg x.2 (Fin.ext (by dsimp only [m] at less ⊢;omega))
      rw [eq] at mem
      rw [Padding.extend,dif_neg less]
      cases h:x.2 i <;> simp_all
  · intro eq mem
    obtain ⟨i,hi,bit⟩:=List.mem_iff_getElem.mp mem
    have top : m+i<x.1:=by rw [len] at hi;omega
    have actual : x.2 ⟨m+i,top⟩=(tail k x)[i]:=by
      simp only [tail,List.getElem_drop,Fields.bits,List.getElem_ofFn];rfl
    rw [←actual,congrFun eq ⟨m+i,top⟩,Padding.extend,dif_neg (by change ¬m+i<m;omega)] at bit
    contradiction

theorem valid (k : ℕ) (x : Input) : discrepancy k x=0 ↔
    x.1=Padding.height k (Padding.originalLength k x.1) ∧ x.2=Padding.extend (Padding.firstBits k x) x.1 := by
  rw [discrepancy,Nat.add_eq_zero_iff,Nat.sub_eq_zero_iff_le,suffix_iff]
  have le:=dominates k x.1
  exact and_congr_left (fun _=>⟨fun h=>Nat.le_antisymm le h,fun h=>h.ge⟩)

theorem decoded (k : ℕ) (x : Input) : Decoder.Optional.coded (Padding.get k x)=
    Fields.word (if discrepancy k x=0 then true::front k x else [false]) := by
  change Decoder.Optional.coded (if _ then some ⟨_,_⟩ else none)=_
  by_cases h:discrepancy k x=0
  · rw [if_pos ((valid k x).mp h),if_pos h]
    exact congrArg (fun w=>Fields.word (true::w)) (raw_front k x)
  · rw [if_neg (fun a=>h ((valid k x).mpr a)),if_neg h]
    rfl

end Paper7.CircuitLanguages.Preparation.Padded
#print axioms Paper7.CircuitLanguages.Preparation.Padded.decoded
