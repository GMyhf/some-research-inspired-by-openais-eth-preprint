import Paper7.GlobalParitySquareSource
import Paper7.GlobalParityPrintedPadding

/-! Starting at the measured old dimension, count its dyadic scales and
retain the unique power in [d+2,2(d+2)). Both the original copy count
and the new vertex range therefore become ordinary counter values. -/
namespace Paper7.GlobalParityDimensionPlan
open WordSimulation WordSimulation.Bitonic WordSimulation.Bitonic.PublicTrace
open MultiTape MultiTape.CounterCode.Stmt.Emitter MultiTape.CounterCode.Stmt.Emitter.Public
open DNNF.Explicit.PinnedFile
theorem cut {t:ℕ} (positive:0<t):Nat.clog 2 (2*t)=Nat.clog 2 t+1:=by
  have h:=GlobalParityBinaryTower.widths t positive;rw [GlobalParityBinaryTower.dimension] at h
  change t≤2^Nat.clog 2 t ∧ 2^Nat.clog 2 t<2*t at h
  have small:= (Nat.lt_clog_iff_pow_lt (by decide:1<2)).mpr h.2
  have large:Nat.clog 2 (2*t)≤Nat.clog 2 t+1:=(Nat.clog_le_iff_le_pow (by decide)).mpr (by rw [pow_succ];omega)
  omega
def scan (t:Term k) (body:ReadPlan (k+1)):ReadPlan k:=
  .dyadic false ((Term.constant 2).times t) (.atLE t.up index body .none_)
theorem scanned (t:Term k) (body:ReadPlan (k+1)) (v:Fin k→ℕ) (m:ℤ→Bool) (positive:0<t.eval v):
    (scan t body).bits v m=body.bits (extend v (2^Nat.clog 2 (t.eval v))) m:=by
  let a:=t.eval v;let q:=Nat.clog 2 a
  have sz:BitStream.addressWidth (2*a)=q+1:=cut positive
  change (List.map _ ((dyads (((Term.constant 2).times t).eval v)).flatMap _))=_
  rw [List.map_flatMap,Term.times_value]
  change (dyads (2*a)).flatMap _=_
  rw [scales (2*a) (by omega),sz,List.flatMap_map]
  calc
    _=(List.range (q+1)).flatMap (fun j=>if j=q then body.bits (extend v (2^j)) m else []):=by
      apply List.flatMap_congr;intro i hi
      change (ReadPlan.atLE t.up index body .none_).bits (extend v (slots i)) m=_
      rw [slots_pow]
      rw [at_le,Term.lifted,index_value]
      have bound:i≤q:=by have z:=List.mem_range.mp hi;omega
      have iff_ : t.eval v ≤ 2^i ↔ i=q := by
        rw [←Nat.clog_le_iff_le_pow (by decide)]
        exact ⟨fun h=>le_antisymm bound h,fun h=>h.ge⟩
      by_cases hit:i=q
      · rw [if_pos hit,if_pos (iff_.mpr hit)]
      · rw [if_neg hit,if_neg (fun h=>hit (iff_.mp h))];rfl
    _=_:=one_at _ _ (Nat.lt_succ_self _) _
def measure (t:Term k) (body:ReadPlan (k+1)):ReadPlan k:=.measured (dyadicLoop false t (letter ())) body
theorem measured (t:Term k) (body:ReadPlan (k+1)) (v:Fin k→ℕ) (m:ℤ→Bool) (pos:0<t.eval v):
    (measure t body).bits v m=body.bits (extend v (Nat.clog 2 (t.eval v))) m:=by
  change body.bits (extend v ((dyadicLoop false t (letter ())).text v).length) m=_
  rw [dyadic_text]
  change body.bits (extend v (((dyads (t.eval v)).flatMap (fun _=>[()])).length)) m=_
  rw [singletons,scales _ pos,List.length_map,List.length_map,List.length_range];rfl
def both (D:Term k) (body:ReadPlan (k+2)):ReadPlan k:=
  let t:=D.plus (.constant 2)
  measure t (scan t.up body)
theorem original (D:Term k) (body:ReadPlan (k+2)) (v:Fin k→ℕ) (m:ℤ→Bool):
    (both D body).bits v m=body.bits (extend (extend v (GlobalParityPrintedPadding.q (D.eval v)))
      (GlobalParityPrintedPadding.size (D.eval v)+2)) m:=by
  let t:=D.plus (.constant 2);have eq:t.eval v=D.eval v+2:=rfl
  change (measure t (scan t.up body)).bits v m=_
  rw [measured _ _ _ _ (by omega),scanned _ _ _ _ (by rw [Term.lifted];omega),Term.lifted,
    (GlobalParityPrintedPadding.parameters (D.eval v)).2.1];rfl
#print axioms original
end Paper7.GlobalParityDimensionPlan
