import Paper7.NativeDfsScheduleNumbers
import Paper7.NativeDfsParameterTuple
import Paper7.NativePhysicalStreamFile
/-! Decide at the original source integers whether a call lies in
the asymptotic regime and exceeds the exact integer edge cutoff.
Floor log and integer square root are both computed on the machine. -/
namespace Paper7.NativeDfsActive.Cut
open NativePhysicalSlots.File NativeDfsControl NativeDfsControl.Files NativeDfsSchedule NativePhysicalSlots.Stream NativeBinary
open PermissionBarePhysicalField PermissionBareRecordRelation PermissionExposedPublicPowers
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def values (E s δ:ℕ):Fin 3→ℕ:=![E,s,δ]
def limit:Term 3:=(((Term.var 0).plus (.var 1)).plus (.var 2)).plus (.constant 3)
def logarithm:Field 3:=logField (.constant 0) limit (.var 1) (.var 2)
def square:Field 4:=sqrtField index
def verdict (L:ℕ):Test 5:=
  .both (.neg (less index.up (.constant L))) (.both (less (.constant 0) (Term.var (k:=3) 0).up.up)
    (.neg (less (((Term.var (k:=3) 0).up.up.minus (.constant 1)).times index) (Term.var (k:=3) 1).up.up)))
def plan (L:ℕ):Plan 3:=select_ logarithm.test (select_ square.test (put (.pure_ (verdict L))))

theorem ceil_test (s r E:ℕ) (hr:0<r):(s+r-1)/r<E ↔ 0<E ∧ s≤(E-1)*r:=by
  cases E with
  | zero=>simp
  | succ E=>rw [Nat.div_lt_iff_lt_mul hr,Nat.succ_mul];simp only [Nat.succ_sub_one,Nat.zero_lt_succ,true_and];omega

def keeps (L E s δ:ℕ):Bool:=decide (L≤(s/δ).log2 ∧ NativePrinted.leafThreshold s (s/δ).log2<E)

theorem computed (L E s δ:ℕ) (low:0<L) (pos:0<δ) (live:δ≤s):
    let v:=values E s δ;let U:=limit.eval v;let m:=rows 0 (memory []) ((family (.constant 0) limit).rows v)
    let C:=(top (.constant 0) limit).eval v;text_ U m C (plan L) v=[keeps L E s δ]:=by
  let v:=values E s δ;let U:=limit.eval v;let m:=rows 0 (memory []) ((family (.constant 0) limit).rows v)
  let C:=(top (.constant 0) limit).eval v;let l:=(s/δ).log2;let q:=l.sqrt
  have size:U=E+s+δ+3:=rfl
  have bound:l≤s:=(Nat.log2_le_self _).trans (Nat.div_le_self ..)
  have logs:=ratio_log (.constant 0) limit (.var 1) (.var 2) v m C (power_grid (.constant 0) limit v (memory [])).1 pos live
    (show s≤U by omega)
  have first:=selected_ logarithm.test (select_ square.test (put (.pure_ (verdict L)))) U m C l v (by omega) (fun i _=>logs.2 i)
  have sqrt_:=square_root (index:Term 4) (extend v l) m C
  have qq:q≤l:=Nat.sqrt_le_self l
  have second:=selected_ square.test (put (.pure_ (verdict L))) U m C q (extend v l) (by omega) (fun i _=>sqrt_.2 i)
  apply first.trans;apply second.trans
  rw [one_];apply congrArg (fun b:Bool=>[b]);apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Rel.holds,verdict,Test.holds,less_,Term.times_value,Term.lifted,index_value,Nat.not_lt,keeps]
  change (L≤l ∧ 0<E ∧ s≤(E-1)*q)↔(L≤l ∧ NativePrinted.leafThreshold s l<E)
  by_cases enough:L≤l
  · have positive:0<q:=Nat.sqrt_pos.mpr (low.trans_le enough)
    exact and_congr_right (fun _=>(ceil_test s q E positive).symm)
  · simp [enough]

theorem ordinary {α:Type u} (src:α→Word) (E s δ:α→ℕ) (L:ℕ) (low:0<L)
    (params:∀j,Prints src (fun i=>tally (values (E i) (s i) (δ i) j)))
    (pos:∀i,0<δ i) (live:∀i,δ i≤s i):Prints src (fun i=>[keeps L (E i) (s i) (δ i)]):=by
  let hk:3≤252:=by decide
  have ask:=Files.frame src hk (fun i=>values (E i) (s i) (δ i)) (fun _=>[]) params (constant src [])
  obtain ⟨D,o,F,A,e,clk,emits⟩:=physical hk (family (.constant 0) limit) (plan L) limit (top (.constant 0) limit)
  apply ask.raw clk;intro i;let v:=values (E i) (s i) (δ i)
  have positive:0<limit.eval v:=by change 0<E i+s i+δ i+3;omega
  exact (emits v [] positive).trans (computed L (E i) (s i) (δ i) low (pos i) (live i))
end Paper7.NativeDfsActive.Cut
#print axioms Paper7.NativeDfsActive.Cut.ordinary
