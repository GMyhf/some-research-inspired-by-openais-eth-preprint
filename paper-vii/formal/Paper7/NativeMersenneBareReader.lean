import Paper7.NativeMersenneBareDimensions
import Paper7.NativeMersenneBareSeed
import Paper7.NativeGraphMeasuredFields

/-! Emit the input for the scalar computation from the original edge
count and starting precision. It computes the bit length and the dyadic
half-grid on a real power grid, solves all three exact integer geometry
equations, and spells every byte of the selected original word file. -/
noncomputable section
namespace Paper7.NativeMersenne.Reader
open NativePhysicalSlots.Stream NativePhysicalSlots.File PermissionBareRecordRelation
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Public NativeBinary CircuitLanguages
open Machine
open scoped Polynomial

def limitT:Term 2:=
  ((mult 2 (.var 1)).plus (mult 128 ((inc (.var 0)).times (inc (.var 0))))).plus (.constant 10)
def budget (M p:ℕ):Fin 2→ℕ:=![M,p]
theorem limit_value (M p:ℕ):limitT.eval (budget M p)=Scale.limit M p:=by
  simp only [limitT,budget,Scale.limit,mult,inc,Term.plus,Term.times_value,Term.eval,Bin.eval,pow_two];rw [Nat.mul_comm p 2];rfl

def equalChoice (x y:Term (k+1)) (P:Plan (k+1)):Plan k:=select_ (.pure_ (.eq x y)) P

theorem equality (x y:Term (k+1)) (P:Plan (k+1)) (U:ℕ) (m:ℤ→Bool) (C u:ℕ) (v:Fin k→ℕ) (small:u<U)
    (unique:∀j,x.eval (extend v j)=y.eval (extend v j) ↔ j=u):
    text_ U m C (equalChoice x y P) v=text_ U m C P (extend v u):=
  selected_ _ _ _ _ _ _ _ small (fun j _=>unique j)

def price:Term 7:=
  ((Term.var 1).plus ((mult 8 (.var 6)).times (twice (.var 4)))).plus ((mult 8 (.var 0)).times (inc (.var 3)))
def args:Fin 6→Term 7:=![price,.constant 1,.constant 0,.var 3,.var 4,.var 5]
def seed:Plan 7:=.seq (literal [true]) (many ((twice price).minus (.constant 1)) false)
def spelling:Plan 7:=NativeGraphFrame.frame (by decide:6≤252) (fun i=>NativeGraphFrame.unary (by decide) i (args i)) seed
def scanH:Plan 6:=equalChoice ((Term.var 3).times (last 6)) (mult 6 (.var 0)) spelling
def scanB:Plan 5:=equalChoice ((last 5).times (twice (.var 4))) (.var 0) scanH
def half:Plan 4:=choosePower limitT.up.up limitT.up.up ((Term.var 3).minus (.constant 1)) scanB
def dimension:Plan 3:=equalChoice (inc (mult 65536 (last 3))) (.var 2) half
def root:Plan 2:=chooseWidth limitT limitT (.var 0) dimension

def v2 (s p:ℕ):Fin 2→ℕ:=budget (Scale.edges s) p
def v3 (s p:ℕ):Fin 3→ℕ:=extend (v2 s p) (Scale.edges s).size
def v4 (s p:ℕ):Fin 4→ℕ:=extend (v3 s p) (Scale.a s)
def v5 (s p:ℕ):Fin 5→ℕ:=extend (v4 s p) (Scale.side s/2)
def v6 (s p:ℕ):Fin 6→ℕ:=extend (v5 s p) (Scale.allPackets s)
def v7 (s p:ℕ):Fin 7→ℕ:=extend (v6 s p) (Scale.height s)

theorem slot_values (E p size a H B h:ℕ):
    let z:=extend (extend (extend (extend (extend (budget E p) size) a) H) B) h
    z 0=E ∧ z 1=p ∧ z 2=size ∧ z 3=a ∧ z 4=H ∧ z 5=B ∧ z 6=h:=⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem final_price (s p:ℕ):price.eval (v7 s p)=Scale.width s p:=by
  have fs:=slot_values (Scale.edges s) p (Scale.edges s).size (Scale.a s) (Scale.side s/2) (Scale.allPackets s) (Scale.height s)
  have hp:=Scale.root_sizes s p
  have e:2*(Scale.side s/2)=Scale.side s:=by
    rw [←hp.2.2.2.1,←pow_succ',Nat.sub_add_cancel (by have h:=Scale.pos_a s;omega)];rfl
  simp only [price,mult,twice,inc,Term.plus,Term.times_value,Term.eval,Bin.eval,Scale.width]
  change _=p+8*Scale.height s*Scale.side s+8*Scale.edges s*(Scale.a s+1)
  have z:=congrArg (fun n=>p+8*Scale.height s*n+8*Scale.edges s*(Scale.a s+1)) e
  exact z

theorem decodeArgs (E p size a H B h:ℕ):
    let z:=extend (extend (extend (extend (extend (budget E p) size) a) H) B) h
    Family.Window.args args z=params (price.eval z) 1 0 a H B:=by
  funext i;fin_cases i <;>rfl

theorem all_small (W a H B U:ℕ) (hw:W≤U) (hu:1≤U) (ha:a≤U) (hh:H≤U) (hb:B≤U):
    ∀i,params W 1 0 a H B i≤U:=by
  intro i;fin_cases i
  exacts [hw,hu,Nat.zero_le _,ha,hh,hb]

theorem header (s p:ℕ) (m:ℤ→Bool) (C:ℕ):
    let U:=Scale.limit (Scale.edges s) p;let w:=Scale.width s p
    text_ U m C spelling (v7 s p)=Fields.bits (RawFamily.binarySource (by decide:6≤252) (dims s p 1 0)
      (payload (Polynomial.X:TruncatedProbeMenu.Base[X]) Polynomial.monic_X (n:=0) Polynomial.natDegree_X w 1)):=by
  let U:=Scale.limit (Scale.edges s) p;let w:=Scale.width s p
  obtain ⟨large,_,_,_,sa,sk,b,_,pw,tw,_⟩:=Scale.root_sizes s p
  have wpos:0<w:=(Scale.printed_width s p).2
  have av:Family.Window.args args (v7 s p)=dims s p 1 0:=
    (decodeArgs (Scale.edges s) p (Scale.edges s).size (Scale.a s) (Scale.side s/2) (Scale.allPackets s) (Scale.height s)).trans
      (congrArg (fun w=>params w 1 0 (Scale.a s) (Scale.side s/2) (Scale.allPackets s)) (final_price s p))
  have small:∀i,(args i).eval (v7 s p)≤U:=by
    intro i;change Family.Window.args args (v7 s p) i≤U;rw [av]
    exact all_small _ _ _ _ _ pw.le (by dsimp [U,Scale.limit];omega) sa.le
      ((Nat.div_le_self _ _).trans (sk.trans large.le)) (b.trans large.le) i
  have lo:((twice price).minus (.constant 1)).eval (v7 s p)=2*w-1:=by
    simp only [Term.minus,twice,Term.eval,Bin.eval,Term.times_value,final_price];rfl
  have data:text_ U m C seed (v7 s p)=payload (Polynomial.X:TruncatedProbeMenu.Base[X]) Polynomial.monic_X (n:=0) Polynomial.natDegree_X w 1:=by
    rw [scalar_payload w wpos]
    change text_ U m C (literal [true]) _++text_ U m C (many _ false) _=_
    rw [literal_,many_ _ false U m C (v7 s p) (lo ▸ Nat.le_trans (Nat.sub_le _ _) tw),lo];rfl
  dsimp only;rw [spelling,NativeGraphFrame.framed _ _ _ _ _ _ _ small,data]
  exact congrArg (fun v=>Fields.bits (RawFamily.binarySource (by decide:6≤252) v _)) av

end Paper7.NativeMersenne.Reader
#print axioms Paper7.NativeMersenne.Reader.header
