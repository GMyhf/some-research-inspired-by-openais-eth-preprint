import Paper7.CircuitOracleWitnessAddressRead
import Paper7.CircuitOracleCompactChoose
import Paper7.CircuitOracleQuerySegmentGrid

namespace Paper7.CircuitLanguages.Relativized.WitnessFlags
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Preparation.ResidueHeaders Preparation.ResidueVerdict
open QuerySegments WitnessShape Gates

def start (l b : Term d):=(l.plus (.constant 4)).plus (b.times (.constant 3))
def step_ (b : Term d):=(Term.constant 7).plus (b.times (.constant 2))
def addr (base stride j : Term d) (offset : ℕ):=(base.plus (j.times stride)).plus (.constant offset)
def tags_ (base stride j : Term d):Formula d:=every (j.plus (.constant 1)) (.bit (addr base.up stride.up (last d) 1))
def position (N i l b : Term d):Formula d:=
  let base:=start l b
  let stride:=step_ b
  .any (N.plus (.constant 1)) (Formula.binary (· && ·)
    (.branch i.up (addr base.up stride.up (last d) 5) (.fixed true) (.fixed false)) (tags_ base.up stride.up (last d)))
def marker (N i : Term k):Formula k:=
  CompactMemory.pick N (Preparation.ResidueHeaders.header (.constant 1) (last k)) (
    CompactMemory.pick N.up (Preparation.ResidueHeaders.header ((last k).up.plus (.constant 3)) (last (k+1)))
      (position N.up.up i.up.up (last k).up (last (k+1))))

theorem tags_value (base stride j : Term d) (v : Fin d→ℕ) (raw_ : ℤ→Bool):
    (tags_ base stride j).value v raw_=true↔∀h≤j.eval v,raw_ (base.eval v+h*stride.eval v+1:ℕ)=true:=by
  simp only [tags_,every_iff,UniformTableau.bit_value,addr,Term.plus,Term.eval,Bin.eval,Term.times_value,Term.lifted,last_at,Nat.lt_succ_iff]

theorem position_value (N i l b : Term d) (v : Fin d→ℕ) (raw_ : ℤ→Bool):
    let base:=(start l b).eval v;let stride:=(step_ b).eval v
    (position N i l b).value v raw_=true↔∃j≤N.eval v,i.eval v=base+j*stride+5 ∧ ∀h≤j,raw_ (base+h*stride+1:ℕ)=true:=by
  dsimp only
  simp only [position,Formula.any_value,List.any_eq_true,List.mem_range,Formula.binary_value,Bool.and_eq_true,tags_value,
    UniformTableau.branch_value,addr,Term.plus,Term.eval,Bin.eval,Term.times_value,Term.lifted,last_at,Nat.lt_succ_iff]
  exact exists_congr (fun j=>and_congr_right (fun _=>and_congr_left (fun _=>by split <;>simp_all [Formula.value,Formula.tree,Expr.value])))

def IsFlag (c : Circuit w) (i : ℕ):Prop:=∃j:Fin w,i=(preamble c).length+j.val*span c+5
instance (c : Circuit w) (i : ℕ):Decidable (IsFlag c i):=inferInstanceAs (Decidable (∃j:Fin w,i=(preamble c).length+j.val*span c+5))

theorem marked (e : ℕ→ℕ) (c : Circuit w) (s : Word) (N i : Term k) (v : Fin k→ℕ)
    (size:N.eval v=(WitnessSearch.address e c s).length):
    (marker N i).value v (Streaming.sym false (WitnessSearch.address e c s))=decide (IsFlag c (i.eval v)):=by
  let q:=WitnessSearch.address e c s
  let m:=Streaming.sym false q
  have hh:=headings e c s
  have ht:=tags e c s
  have room:((preamble c).length+w*span c)≤N.eval v:=by rw [size,actual,List.length_append,List.length_append,switch_length];omega
  have plen:=prefix_length c
  have wsm:w≤w*span c:=by simpa only [Nat.mul_one] using Nat.mul_le_mul_left w (show 1≤span c by dsimp [span];omega)
  have one (j : ℕ) (_:j≤N.eval v):
      (Preparation.ResidueHeaders.header (.constant 1) (last k)).value (extend v j) m=true↔j=size_ c:=by
    rw [header_iff,last_at];exact ⟨fun h=>unique h hh.1,fun eq=>eq ▸ hh.1⟩
  let V:=extend v (size_ c)
  have two (j : ℕ) (_:j≤N.up.eval V):
      (Preparation.ResidueHeaders.header ((last k).up.plus (.constant 3)) (last (k+1))).value (extend V j) m=true↔j=wide c:=by
    rw [header_iff,last_at];change Header m ((last k).up.eval (extend V j)+3) j↔_
    rw [Term.lifted,last_at];exact ⟨fun h=>unique h hh.2,fun eq=>eq ▸ hh.2⟩
  change (marker N i).value v m=_
  rw [marker,CompactMemory.pick_value _ _ _ _ _ _ (by omega) one,CompactMemory.pick_value _ _ _ _ _ _ (by rw [Term.lifted];omega) two]
  apply Bool.eq_iff_iff.mpr
  have where_:=position_value N.up.up i.up.up (last k).up (last (k+1)) (extend V (wide c)) m
  dsimp only at where_
  rw [where_,decide_eq_true_eq]
  simp only [start,step_,V,Term.plus,Term.eval,Bin.eval,Term.times_value,Term.lifted,last_at]
  rw [show size_ c+4+wide c*3=(preamble c).length from by omega,show 7+wide c*2=span c by dsimp [span];omega]
  constructor
  · rintro ⟨j,_,eq,ok⟩
    have fit:j<w:=by by_contra h;exact Bool.noConfusion (ht.2.symm.trans (ok w (by omega)))
    exact ⟨⟨j,fit⟩,eq⟩
  · rintro ⟨j,eq⟩
    exact ⟨j.val,by have:=j.isLt;omega,eq,fun h le=>ht.1 h (le.trans_lt j.isLt)⟩

end Paper7.CircuitLanguages.Relativized.WitnessFlags
#print axioms Paper7.CircuitLanguages.Relativized.WitnessFlags.marked
