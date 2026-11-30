import Paper7.BackdoorPhysicalTrail

namespace Paper7.QuadraticVerifier.BackdoorCount.Explicit.Counter
open Logic Scan CircuitBlocks.Boundary CircuitBlocks.Boundary.Source CircuitBlocks.Boundary.BlockEntry
open NativeBinary CircuitLanguages.Preparation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

structure Array (k:ℕ) where
  length:Term k
  ones:Term k
  twos:Term k
def Array.up (a:Array k):Array (k+1):=⟨a.length.up,a.ones.up,a.twos.up⟩
structure Source (a:Array k) (v:Fin k→ℕ) (m:ℤ→Bool) (D:ℕ) (ds:List (Fin 3)):Prop where
  len:a.length.eval v=ds.length
  oneRoom:a.ones.eval v+ds.length≤D
  twoRoom:a.twos.eval v+ds.length≤D
  first_:Line m (a.ones.eval v) ds.length (flagAt ds 1)
  second:Line m (a.twos.eval v) ds.length (flagAt ds 2)

theorem Source.up {a:Array k} {ds:List (Fin 3)} (s:Source a v m D ds) (i:ℕ):Source a.up (extend v i) m D ds:=by
  constructor <;>simp only [Array.up,Term.lifted] <;>first |exact s.len|exact s.oneRoom|exact s.twoRoom|exact s.first_|exact s.second

def carry (a:Array k) (i:Term k):Formula k:=ResidueVerdict.every i (lineBit a.twos.up (last k))
theorem carried {a:Array k} {ds:List (Fin 3)} (s:Source a v m D ds) (i:Term k) (bi:i.eval v≤ds.length):
    (carry a i).Yields v m D (Trits.carries ds (i.eval v)):=by
  let body:=lineBit a.twos.up (last k)
  have rd (j:ℕ) (hj:j < i.eval v):body.Yields (extend v j) m D (flagAt ds 2 j):=by
    let u:=s.up j
    simpa only [last_value] using line_at a.twos.up (last k) (extend v j) m ds.length D (flagAt ds 2)
      u.twoRoom (by rw [last_value];exact hj.trans_le bi) u.second
  refine ⟨ResidueVerdict.every_safe i body v D (fun j h=>(rd j h).1),Bool.eq_iff_iff.mpr ?_⟩
  rw [carry,ResidueVerdict.every_iff,Trits.carries_iff ds _ bi]
  exact forall_congr' (fun j=>forall_congr' (fun hj=>by rw [(rd j hj).2,flagAt,decide_eq_true_eq]))

def digitBit (a:Array k) (lane:Bool) (i:Term k):Formula k:=
  let o:=lineBit a.ones i;let t:=lineBit a.twos i
  choose (carry a i) (if lane then o else both (negative o) (negative t)) (if lane then t else o)

theorem changed {a:Array k} {ds:List (Fin 3)} (s:Source a v m D ds) (lane:Bool) (i:Term k) (hi:i.eval v<ds.length):
    (digitBit a lane i).Yields v m D (flagAt (Trits.advance ds).2 (if lane then 2 else 1) (i.eval v)):=by
  let d:=Trits.digit ds (i.eval v);let c:=Trits.carries ds (i.eval v)
  have a1:=line_at a.ones i v m _ D (flagAt ds 1) s.oneRoom hi s.first_
  have a2:=line_at a.twos i v m _ D (flagAt ds 2) s.twoRoom hi s.second
  have ca:=carried s i hi.le
  have neither:=((Test.of_bit a1).negative.both (Test.of_bit a2).negative).bit
    (b:=!(flagAt ds 1 (i.eval v)) && !(flagAt ds 2 (i.eval v))) (by simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff])
  cases lane with
  | true=>
    have z:=choose_yields _ _ _ ca a1 a2
    apply And.intro z.1;apply z.2.trans
    simp only [flagAt,Trits.advance_digit ds _ hi,if_true]
    change (if c then decide (d=1) else decide (d=2))=decide ((if c then d+1 else d)=2)
    exact (by decide : ∀(c:Bool) (d:Fin 3),(if c then decide (d=1) else decide (d=2))=decide ((if c then d+1 else d)=2)) c d
  | false=>
    have z:=choose_yields _ _ _ ca neither a1
    apply And.intro z.1;apply z.2.trans
    simp only [flagAt,Trits.advance_digit ds _ hi,Bool.false_eq_true,if_false]
    change (if c then !(decide (d=1)) && !(decide (d=2)) else decide (d=1))=decide ((if c then d+1 else d)=1)
    exact (by decide : ∀(c:Bool) (d:Fin 3),(if c then !(decide (d=1)) && !(decide (d=2)) else decide (d=1))=decide ((if c then d+1 else d)=1)) c d

end Paper7.QuadraticVerifier.BackdoorCount.Explicit.Counter
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Explicit.Counter.changed
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Explicit.Counter.carried
