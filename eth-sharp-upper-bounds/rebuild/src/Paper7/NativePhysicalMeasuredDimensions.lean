import Paper7.NativePhysicalBinaryRead
import Mathlib.Data.Nat.Size

/-! The dyadic dimensions and the binary widths are recovered from
the original integer parameters. No exponentiation instruction or
advised logarithm is added to the ordinary physical program. -/
namespace Paper7.NativePhysicalSlots.File
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Flat Interpreter Public BooleanTree PermissionBareRecordRelation PermissionExposedPublicPowers
open PermissionExposedPackingFormula

def powerAt (base lim n x:Term k):Rel k:=.read (addr base lim n x)
def lowerPower (base lim n x:Term k):Rel k:=
  .ex (x.plus (.constant 1)) (powerAt base.up lim.up n.up index)
def widthAt (b lim x i:Term k):Rel k:=
  .and (.not (lowerPower b lim i x))
    (.or (.pure_ (.eq i (.constant 0))) (lowerPower b lim (i.minus (.constant 1)) x))

theorem power_grid (base lim:Term k) (v:Fin k→ℕ) (m:ℤ→Bool):
    let mid:=rows 0 m ((family base lim).rows v)
    Powers mid (base.eval v) (lim.eval v) ((top base lim).eval v) ∧ agree (base.eval v) mid m:=by
  obtain ⟨value,prior⟩:=computed base lim v m
  refine ⟨?_,prior⟩;intro i hi j hj
  refine ⟨?_,value i hi j hj⟩
  let a:=base.eval v;let U:=lim.eval v
  have ix:=Cuboid.inside a (U+1) 1 (U+1) i 0 j (by omega) (by decide) (by omega)
  change _<a+((inc lim).times (inc lim)).eval v
  rw [Term.times_value]
  change _<a+(U+1)*(U+1)
  simpa only [site,Nat.one_mul] using ix

theorem read_power (base lim n x:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ) (grid:Powers m (base.eval v) (lim.eval v) C)
    (exp_:n.eval v≤lim.eval v) (size:x.eval v≤lim.eval v):
    (powerAt base lim n x).holds v m C ↔ x.eval v=2^n.eval v:=by
  have h:=grid _ exp_ _ size
  change ((addr base lim n x).eval v<C∧m ((addr base lim n x).eval v)=true)↔_
  rw [loc,h.2,decide_eq_true_eq,and_iff_right h.1]

theorem lower_ (base lim n x:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ) (grid:Powers m (base.eval v) (lim.eval v) C)
    (exp_:n.eval v≤lim.eval v) (size:x.eval v≤lim.eval v):
    (lowerPower base lim n x).holds v m C↔2^n.eval v≤x.eval v:=by
  have at_ (j:ℕ) (hj:j≤x.eval v):
      (powerAt base.up lim.up n.up index).holds (extend v j) m C↔j=2^n.eval v:=by
    rw [read_power]
    · rw [Term.lifted,index_value]
    · simpa only [Term.lifted] using grid
    · simpa only [Term.lifted] using exp_
    · rw [index_value,Term.lifted];exact hj.trans size
  change (∃j<x.eval v+1,_)↔_
  constructor
  · rintro ⟨j,h,yes⟩;rw [←(at_ j (by omega)).mp yes];omega
  · intro yes;exact ⟨_,Nat.lt_succ_of_le yes,(at_ _ yes).mpr rfl⟩

theorem measured_width (b lim x i:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ) (grid:Powers m (b.eval v) (lim.eval v) C)
    (room:i.eval v≤lim.eval v) (bounded:x.eval v≤lim.eval v):
    (widthAt b lim x i).holds v m C↔i.eval v=(x.eval v).size:=by
  have prev:((i.minus (.constant 1)).eval v)≤lim.eval v:=by change i.eval v-1≤_;omega
  change (¬(lowerPower b lim i x).holds v m C∧(i.eval v=0∨(lowerPower b lim (i.minus (.constant 1)) x).holds v m C))↔_
  rw [lower_ _ _ _ _ _ _ _ grid room bounded,lower_ _ _ _ _ _ _ _ grid prev bounded,←Nat.lt_size,←Nat.lt_size]
  change (¬i.eval v<(x.eval v).size∧(i.eval v=0∨i.eval v-1<(x.eval v).size))↔_;omega
end Paper7.NativePhysicalSlots.File
#print axioms Paper7.NativePhysicalSlots.File.measured_width
