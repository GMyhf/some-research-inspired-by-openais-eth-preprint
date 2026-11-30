import Paper7.BackdoorPhysicalChoice

namespace Paper7.QuadraticVerifier.BackdoorCount.Explicit.Scan
open Logic CircuitBlocks.Boundary CircuitBlocks.Boundary.Source CircuitBlocks.Boundary.BlockEntry
open NativeBinary CircuitLanguages.Preparation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand

structure Command (k:ℕ) where
  allow:Term k
  one:Term k
  two:Term k
def Command.up (G:Command k):Command (k+1):=⟨G.allow.up,G.one.up,G.two.up⟩

structure Ready (G:Command k) (v:Fin k→ℕ) (m:ℤ→Bool) (D:ℕ) (A:Support n) (d:Fin 3):Prop where
  allowRoom:G.allow.eval v+n≤D
  oneRoom:G.one.eval v<D
  twoRoom:G.two.eval v<D
  permit:Line m (G.allow.eval v) n (memAt A)
  firstBit:m (G.one.eval v)=decide (d=1)
  secondBit:m (G.two.eval v)=decide (d=2)

theorem Ready.up {G:Command k} {A:Support n} {d:Fin 3} (h:Ready G v m D A d) (j:ℕ):Ready G.up (extend v j) m D A d:=by
  constructor <;>simp only [Command.up,Term.lifted] <;>first |exact h.allowRoom|exact h.oneRoom|exact h.twoRoom|exact h.permit|exact h.firstBit|exact h.secondBit

def byDigit (G:Command k) (c:Coords k) (f:Term k→Formula k):Formula k:=
  choose (.bit G.two) (f c.h) (choose (.bit G.one) (f c.j) (f c.i))

theorem from_choice (p:Term k) (A B:Formula k) (v:Fin k→ℕ) (m:ℤ→Bool) (D:ℕ) {P Q:Prop} {b:Bool}
    (bit_:(Formula.bit p).Yields v m D b) (a:Test A v m D P) (c:Test B v m D Q):
    Test (choose (.bit p) A B) v m D (if b then P else Q):=by
  refine ⟨⟨⟨bit_.1,a.1⟩,bit_.1,c.1⟩,?_⟩
  rw [choose_value,bit_.2];cases b <;>simp only [Bool.false_eq_true,if_false,if_true] <;>first |exact c.2|exact a.2

theorem by_digit {G:Command k} {A:Support n} {d:Fin 3} (h:Ready G v m D A d) (c:Coords k) (t:Triple n) (f:Term k→Formula k)
    (P:Fin n→Prop) (p:Test (f c.i) v m D (P t.first_)) (q:Test (f c.j) v m D (P t.second))
    (z:Test (f c.h) v m D (P t.third)):Test (byDigit G c f) v m D (P (t.at_ d)):=by
  let one:=(bit_yields G.one v m h.oneRoom h.firstBit)
  let two:=(bit_yields G.two v m h.twoRoom h.secondBit)
  have x:=from_choice G.two _ _ v m D two z (from_choice G.one _ _ v m D one q p)
  exact x.congr (by fin_cases d <;>rfl)

def permit (G:Command k) (c:Coords k):Formula k:=byDigit G c (lineBit G.allow)
theorem permit_test {G:Command k} {A:Support n} {d:Fin 3} (h:Ready G v m D A d) (c:Coords k) (t:Triple n) (at_:Names c v t):
    Test (permit G c) v m D (t.at_ d∈A):=by
  have rd (x:Term k) (i:Fin n) (eq:x.eval v=i.val):Test (lineBit G.allow x) v m D (i∈A):=by
    apply (Test.of_bit (line_at G.allow x v m n D (memAt A) h.allowRoom (eq ▸ i.isLt) h.permit)).congr
    rw [eq,mem_at,decide_eq_true_eq]
  exact by_digit h c t _ (·∈A) (rd _ _ at_.1) (rd _ _ at_.2.1) (rd _ _ at_.2.2)

def target (G:Command k) (c:Coords k) (x:Term k):Formula k:=byDigit G c (fun y=>eqBit y x)
theorem target_test {G:Command k} {A:Support n} {d:Fin 3} (h:Ready G v m D A d) (c:Coords k) (t:Triple n) (at_:Names c v t)
    (x:Term k) (i:Fin n) (eq:x.eval v=i.val):Test (target G c x) v m D (t.at_ d=i):=by
  have rd (y:Term k) (j:Fin n) (here:y.eval v=j.val):Test (eqBit y x) v m D (j=i):=
    (Test.eq y x v m D).congr (by rw [here,eq];exact ⟨Fin.ext,congrArg Fin.val⟩)
  exact by_digit h c t _ (·=i) (rd _ _ at_.1) (rd _ _ at_.2.1) (rd _ _ at_.2.2)

end Paper7.QuadraticVerifier.BackdoorCount.Explicit.Scan
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Explicit.Scan.permit_test
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Explicit.Scan.target_test
