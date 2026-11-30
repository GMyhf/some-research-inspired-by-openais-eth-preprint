import Paper7.NativePhysicalStreamWords
import Paper7.AlgebraPermissionExposedPairFilter

/-! Paint both the actual occurrence and data bit of each public
script slot. The source is confined to the preceding physical memory
and the resulting finite output includes occupied zero bits. -/
namespace Paper7.NativePhysicalSlots.Stream
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Flat Interpreter
open CircuitLanguages.Preparation PermissionBareRecordRelation
open PermissionExposedPairStream

def origin {k:ℕ}:Fin k→Term (k+2):=fun j=>(Term.var j).up.up

theorem origin_ (v:Fin k→ℕ) (i j:ℕ):Family.Window.args origin (extend (extend v i) j)=v:=by
  funext s;change (Term.var s).up.up.eval (extend (extend v i) j)=_;rw [Term.lifted,Term.lifted];rfl

def rawBit (P:Plan k) (U:Term k):Rel (k+1):=
  let src:=index.up;let target:Term (k+2):=(Term.constant 2).times index
  .ex (width U P).up (.or (.and (.pure_ (.eq src target)) (probe false P origin U.up.up index))
    (.and (.pure_ (.eq src (target.plus (.constant 1)))) (probe true P origin U.up.up index)))

theorem raw_bit (P:Plan k) (U:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C i:ℕ) (pos:0<U.eval v):
    (rawBit P U).holds (extend v i) m C ↔ ∃j<cells (U.eval v) P,
      (i=2*j ∧ (pairAt P (U.eval v) m C v j).1=true)∨(i=2*j+1 ∧ (pairAt P (U.eval v) m C v j).2=true):=by
  let N:=U.eval v
  have core (j:ℕ) (b:Bool):(probe b P origin U.up.up index).holds (extend (extend v i) j) m C↔output b N m C P v j:=by
    rw [addresses,origin_,Term.lifted,Term.lifted,index_value];simp only [Term.lifted];exact pos
  change (∃j<(width U P).up.eval (extend v i),_)↔_
  rw [Term.lifted,width_];apply exists_congr;intro j;apply and_congr_right;intro _
  change ((index.up.eval (extend (extend v i) j)=((Term.constant 2).times index).eval (extend (extend v i) j)∧_)∨(_∧_))↔_
  rw [core j false,core j true]
  simp only [Rel.holds,Test.holds,Term.lifted,Term.times_value,index_value,Term.plus,Term.eval,Bin.eval,pairAt,decide_eq_true_eq];rfl

def writer (P:Plan k) (U dst:Term k):Family k:=ResidueSlices.paint ((.constant 2:Term k).times (width U P)) dst ((rawBit P U).compile dst.up)

theorem raw_value (ps:List Pair_) (i:Fin ps.length) (b:Bool):
    (raw ps)[2*i.val+b.toNat]'(by rw [raw_length];have:=i.isLt;cases b <;>simp only [Bool.toNat_false,Bool.toNat_true] <;>omega)=
    if b then (ps.get i).2 else (ps.get i).1:=by
  induction ps with
  | nil=>exact i.elim0
  | cons t ts ih=>
    refine Fin.cases ?_ (fun j=>?_) i
    · cases b <;>rfl
    · have valid:2*(j.val+1)+b.toNat<([t.1,t.2]++raw ts).length:=by
        have bound:=j.isLt
        cases b <;> simp only [List.length_append,List.length_cons,List.length_nil,raw_length,Bool.toNat_false,Bool.toNat_true] <;>omega
      change ([t.1,t.2]++raw ts)[2*(j.val+1)+b.toNat]'valid=_
      rw [List.getElem_append_right (by simp;omega)]
      have e:2*(j.val+1)+b.toNat-[t.1,t.2].length=2*j.val+b.toNat:=by simp;omega
      simpa only [e,List.get_cons_succ] using ih j

theorem choiceAt (f:ℕ→Pair_) (i j bound:ℕ) (b:Bool) (h:j<bound) (at_:i=2*j+b.toNat):
    (∃t<bound,(i=2*t ∧ (f t).1=true) ∨ (i=2*t+1 ∧ (f t).2=true)) ↔
      (if b then (f j).2 else (f j).1)=true:=by
  cases b with
  | false=>
    simp only [Bool.toNat_false,Nat.add_zero] at at_
    constructor
    · rintro ⟨t,_,yes|no⟩
      · have eq:t=j:=by have hpos:=yes.1;omega
        exact eq ▸ yes.2
      · have impossible:=no.1;omega
    · intro bit;exact ⟨j,h,Or.inl ⟨at_,bit⟩⟩
  | true=>
    simp only [Bool.toNat_true] at at_
    constructor
    · rintro ⟨t,_,no|yes⟩
      · have impossible:=no.1;omega
      · have eq:t=j:=by have hpos:=yes.1;omega
        exact eq ▸ yes.2
    · intro bit;exact ⟨j,h,Or.inr ⟨at_,bit⟩⟩

theorem written (P:Plan k) (U dst:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (positive:0<U.eval v):
    let ps:=pairs P (U.eval v) m (dst.eval v) v
    view (rows 0 m ((writer P U dst).rows v)) (dst.eval v) (raw ps).length=raw ps:=by
  let N:=U.eval v;let A:=dst.eval v;let size:=cells N P;let ps:=pairs P N m A v
  have len:ps.length=size:=by simp only [ps,pairs,List.length_map,List.length_range];rfl
  have tot:((.constant 2:Term k).times (width U P)).eval v=2*size:=by rw [Term.times_value,width_];rfl
  have two:(raw ps).length=2*size:=by rw [raw_length,len]
  let f:=(rawBit P U).compile dst.up
  obtain ⟨at_,_⟩:=ResidueSlices.painted ((.constant 2:Term k).times (width U P)) dst f v m (by
    intro i _;have h:=(rawBit P U).compiled dst.up (extend v i) m
    simpa only [Term.lifted] using h.1)
  dsimp only;change view _ A (raw ps).length=raw ps
  rw [view_ofFn];apply List.ext_getElem
  · exact List.length_ofFn
  intro i hi hj;simp only [List.getElem_ofFn]
  let j:=i/2;let b:=decide (i%2=1)
  have rem:i%2=b.toNat:=by
    have r:i%2<2:=Nat.mod_lt _ (by decide)
    by_cases h:i%2=1
    · simp [b,h]
    · have z:i%2=0:=by omega
      simp [b,z]
  have id_:i=2*j+b.toNat:=by have:=Nat.div_add_mod i 2;omega
  have ij:j<ps.length:=by
    have lower:i<2*size:=two ▸ hj
    rw [len];change i/2<size;omega
  have fbool:((raw ps)[i])=(if b then (ps.get ⟨j,ij⟩).2 else (ps.get ⟨j,ij⟩).1):=by
    have r:=raw_value ps ⟨j,ij⟩ b;simpa only [←id_] using r
  rw [fbool]
  have eq:=at_ ⟨i,by rw [tot,←two];exact hj⟩
  apply eq.trans
  apply Bool.eq_iff_iff.mpr
  have check:=(rawBit P U).compiled dst.up (extend v i) m
  rw [Term.lifted] at check
  change f.value (extend v i) m=true↔_
  apply check.2.trans ((raw_bit P U v m A i positive).trans ?_)
  have pp:(ps.get ⟨j,ij⟩)=pairAt P N m A v j:=by simp [ps,pairs]
  rw [pp]
  exact choiceAt _ i j size b (len ▸ ij) id_

end Paper7.NativePhysicalSlots.Stream
#print axioms Paper7.NativePhysicalSlots.Stream.written
