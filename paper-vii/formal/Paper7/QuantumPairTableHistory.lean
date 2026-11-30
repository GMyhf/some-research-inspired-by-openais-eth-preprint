import Paper7.QuantumGateCatalogue
import Paper7.QuantumMatrixOrdinaryFile

/-! Materialize the fixed four-port local tensor for every actual
two-wire instruction. Its complete table contains 16 input/output
configurations times four cyclotomic coordinates, in signed three-bit
words, and is retained through all later dates. -/
set_option maxRecDepth 8192
namespace Paper7.QuantumPairTable
open QuantumGates QuantumFrontier QuantumCircuit QuantumCircuitFile QuantumGateBytes QuantumGateWalk QuantumGateLiterals
open QuantumCyclotomic QuantumPolynomial QuantumMatrixProgram NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
def width:ℕ:=3
def first_ (l t:ℕ):=l+200*t
def place (l t:Term k):Term k:=l.plus ((Term.constant 200).times t)
def top (l:Term k):Term k:=place l (l.plus (.constant 1))
def gate_:Family 7:=select_ (.var 4) (catalog (.constant width) (place (.var 0) (.var 3)))
def data:Family 1:=bare gate_ (top (.var 0))
def At (l t:ℕ) (g:Double) (m:ℤ→Bool):Prop:=∀a b c d i,
  view m (first_ l t+width+pairPos a b c d i*width) width=encode width (coords (pair g (a,b) (c,d)) i:FinitePrecision.Word width)
theorem pos (l t:Term k) (v:Fin k→ℕ):(place l t).eval v=first_ (l.eval v) (t.eval v):=by simp only [place,first_,Term.plus,Term.times_value,Term.eval,Bin.eval]
theorem written (l t B:ℕ) (z:Gate n) (m:ℤ→Bool):
    let regs_:=regs (parameters l n B) t z;let q:=rows 0 m (gate_.rows regs_)
    agree (first_ l t) q m ∧ ∀(a b:Fin n)(h:a≠b)(g:Double),z=.double a b h g→At l t g q:=by
  let v:=regs (parameters l n B) t z;let W:Term 7:=.constant width;let D:Term 7:=place (.var 0) (.var 3)
  have dest:D.eval v=first_ l t:=pos .. 
  cases z with
  | single j op=>
    have h:=literal₁ (.var 4) W D op v m rfl;exact ⟨dest ▸ h.1,by intros;contradiction⟩
  | double j k dis op=>
    have h:=literal₂ (.var 4) W D op v m rfl
    refine ⟨dest ▸ h.1,?_⟩;intro j' k' d' g eq;cases eq
    intro a b c d i;have out:=h.2 a b c d i
    simpa only [QuantumMatrixProgram.off,Term.plus,Term.times_value,Term.eval,Bin.eval,dest,W] using out
theorem space (l t:ℕ) (a b c d:Bool) (i:Fin 4):first_ l t+width+pairPos a b c d i*width+width≤first_ l (t+1):=by
  have fit:pairPos a b c d i<64:=by cases a <;>cases b <;>cases c <;>cases d <;>fin_cases i <;>decide
  simp only [first_,width];omega
theorem preserved {l t u:ℕ} {m q:ℤ→Bool} (g:Double) (prior:At l t g m) (later:t<u) (saved:agree (first_ l u) q m):At l t g q:=by
  intro a b c d i
  have bound:=space l t a b c d i
  have ord:first_ l (t+1)≤first_ l u:=Nat.add_le_add_left (Nat.mul_le_mul_left 200 later) l
  exact (below_view m q _ _ _ saved (bound.trans ord)).trans (prior a b c d i)
theorem history (gs:List (Gate n)) (x y:Basis n):
    let bs:=write gs x y;let l:=bs.length;let m:=memory bs;let u:=parameters l n n.size
    ∀k, k≤gs.length→∀t:Fin k,∀(a b:Fin n) (h:a≠b) (g:Double), gs[t.val]?=some (.double a b h g)→
      At l t.val g (rows 0 m ((List.range k).flatMap (ideal gate_ gs u))):=by
  let bs:=write gs x y;let l:=bs.length;let u:=parameters l n n.size;let m:=memory bs
  dsimp only;intro k;induction k with
  | zero=>intro _ t;exact Fin.elim0 t
  | succ k ih=>
    intro bound t a b h g spe;have live:k<gs.length:=by omega
    let q:=rows 0 m ((List.range k).flatMap (ideal gate_ gs u))
    obtain ⟨old,now⟩:=written l k n.size gs[k] q
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,rows_append,show ideal gate_ gs u k=gate_.rows (regs u k gs[k]) from dif_pos live]
    by_cases eq:t.val=k
    · have obs:gs[k]=.double a b h g:=by rw [eq,List.getElem?_eq_getElem live] at spe;exact Option.some.inj spe
      rw [eq];exact now a b h g obs
    · have small:t.val<k:=by have ht:=t.isLt;omega
      exact preserved g (ih live.le ⟨t.val,small⟩ a b h g spe) small old
#print axioms history
end Paper7.QuantumPairTable
