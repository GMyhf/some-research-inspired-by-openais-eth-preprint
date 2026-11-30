import Paper7.NativeHermiteMeshNodes
import Paper7.NativeDfsPointFields
import Paper7.NativePhysicalStreamMap

/-! Real multiplicity flags use the two neighbouring dyadic residue
tests for each slot. At the center all slots have multiplicity zero. -/
noncomputable section
namespace Paper7.NativeHermiteMachine.Mesh
open NativeDfsSchedule.Point NativeDfsSchedule.Point.Menu NativePhysicalSlots.File NativePhysicalSlots.Stream
open NativePole NativeHistogram NativePackets FinitePrecision NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open PermissionBareRecordRelation PermissionBarePhysicalField
attribute [local instance] Classical.propDecidable

def active (b lim q L u h r:Term k):Rel k:=
  .and (.not (.pure_ (.eq q L))) (.ex u (.and (levelTest b.up lim.up q.up L.up index)
    (.pure_ (less r.up (h.up.times (u.up.minus index))))))

theorem active_ (b lim q L u h r:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C a:ℕ)
    (grid:Powers m (b.eval v) (lim.eval v) C) (qfit:q.eval v<2^(a+1))
    (center:L.eval v=2^a) (budget:2^a≤lim.eval v):
    (active b lim q L u h r).holds v m C ↔r.eval v<orderAt a (u.eval v) (h.eval v) (q.eval v):=by
  let Q:=q.eval v;let w:Word (a+1):=(Q:Word (a+1));let o:=NativePackets.origin a
  have loc:w.val=Q:=ZMod.val_natCast_of_lt qfit
  change (¬Q=L.eval v ∧ ∃j<u.eval v, _ ∧ (less r.up (h.up.times (u.up.minus index))).holds (extend v j))↔_
  rw [center,orderAt]
  by_cases same:Q=2^a
  · rw [if_pos same];simp [same]
  · rw [if_neg same,and_iff_right same]
    have neq:w≠o:=fun eq=>same (loc.symm.trans ((congrArg ZMod.val eq).trans (originVal a)))
    have bound:level o w≤a:=by have lt:=level_lt neq.symm;change level o w<a+1 at lt;omega
    have indexAt (j:ℕ):(levelTest b.up lim.up q.up L.up index).holds (extend v j) m C↔j=level o w:=by
      have hh:=tested b.up lim.up q.up L.up index (extend v j) m C o w neq
      simp only [Term.lifted,index_value] at hh
      exact hh loc.symm (center.trans (originVal a).symm) grid ((Nat.pow_le_pow_right (by decide:0<2) bound).trans budget)
    have lessAt (j:ℕ):(less r.up (h.up.times (u.up.minus index))).holds (extend v j)↔r.eval v<h.eval v*(u.eval v-j):=by
      rw [less_,Term.lifted,Term.times_value,Term.lifted];change _<h.eval v*(u.up.eval (extend v j)-index.eval (extend v j))↔_
      rw [Term.lifted,index_value]
    constructor
    · rintro ⟨j,_,hit,mark⟩;rw [(indexAt j).mp hit] at mark
      exact (lessAt _).mp mark
    · intro mark
      have window:level o w<u.eval v:=by
        by_contra! no
        have bad:=Nat.sub_eq_zero_of_le no
        change r.eval v<h.eval v*(u.eval v-level o w) at mark
        rw [bad,Nat.mul_zero] at mark;omega
      exact ⟨_,window,(indexAt _).mpr rfl,(lessAt _).mpr mark⟩

def flagWord (w:Term k) (f:Rel k):Plan k:=.seq (put f) (many (w.minus (.constant 1)) false)

theorem flag_word (w:Term k) (f:Rel k) (v:Fin k→ℕ) (m:ℤ→Bool) (C U:ℕ) (p:Prop) [Decidable p]
    (real:f.holds v m C ↔p) (pos:0<w.eval v) (room:w.eval v≤U):
    text_ U m C (flagWord w f) v=encode (w.eval v) ((if p then 1 else 0:ℤ):Word (w.eval v)):=by
  rw [flagWord,text_,one_,many_ _ _ _ _ _ _ ((Nat.sub_le ..).trans room)]
  change [decide (f.holds v m C)]++List.replicate (w.eval v-1) false=_
  rw [determined (decide p) _ (⟨fun h=>decide_eq_true (real.mp h),fun h=>real.mpr (of_decide_eq_true h)⟩)]
  generalize w.eval v=W at pos ⊢
  obtain ⟨z,rfl⟩:=Nat.exists_eq_succ_of_ne_zero pos.ne'
  by_cases yes:p
  · rw [if_pos yes,decide_eq_true yes,Int.cast_one,show (1:Word (z+1))=(1:ℕ) by simp,encode_cast,BitStream.low]
    simp [low_zero]
  · rw [if_neg yes,decide_eq_false yes,Int.cast_zero,show (0:Word (z+1))=(0:ℕ) by simp,encode_cast,low_zero,List.replicate_succ]
    simp
end Paper7.NativeHermiteMachine.Mesh
#print axioms Paper7.NativeHermiteMachine.Mesh.active_
#print axioms Paper7.NativeHermiteMachine.Mesh.flag_word
