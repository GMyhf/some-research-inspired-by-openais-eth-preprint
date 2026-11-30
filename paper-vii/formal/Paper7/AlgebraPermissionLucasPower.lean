import Paper7.AlgebraPermissionTransferFourConst
import Paper7.AlgebraPermissionTransferFourPower
import Paper7.AlgebraPermissionTransferReturnedWord

/-! Construct a fixed integer companion and the identity from real
constant bits, then compute every intermediate matrix product on the
original tape. The width and the number of products are parameters. -/
namespace Paper7.PermissionLucasPower
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionTransferCompute PermissionTransferFourRows PermissionTransferFourPower

def one (base:Term d):=base.plus (.constant 1)
def factorAt (w base:Term d):=(one base).plus w
def initial (w base:Term d):=(factorAt w base).plus (w.times (.constant 4))
def output (w base n:Term d):=slotT w (initial w base) n

def program (x:Four) (w base n:Term d):Family d:=
  let unit:=one base;let f:=factorAt w base;let a:=initial w base
  .seq (.seq (.seq (PermissionTransferReturnedWord.seedT w base) (PermissionTransferFourConst.emit x w unit f))
    (PermissionTransferFourConst.emit eye w unit a)) (PermissionTransferFourPower.emit w a f unit n)

theorem computed (x:Four) (w base n:Term d) (v:Fin d→ℕ) (m:ℤ→Bool):
    let r:=rows 0 m ((program x w base n).rows v)
    (∀j:ℕ,j<base.eval v→ r j=m j) ∧ Holds (w.eval v) ((output w base n).eval v) r (power eye x (n.eval v)):=by
  let W:=w.eval v;let b:=base.eval v;let u:=b+1;let F:=u+W;let a:=F+W*4
  let mem:=rows 0 m (PermissionTransferReturnedWord.seed W b)
  let set_:=rows 0 mem (PermissionTransferFourConst.code_ x W u F)
  let start:=rows 0 set_ (PermissionTransferFourConst.code_ eye W u a)
  obtain ⟨s0,uv⟩:=PermissionTransferReturnedWord.ready W b m
  obtain ⟨s1,fv⟩:=PermissionTransferFourConst.value x W u F mem le_rfl uv
  have ua:NativeBinary.view set_ u W=encode W (1:Word W):=(below_view mem set_ F u W s1 le_rfl).trans uv
  obtain ⟨s2,eyeval⟩:=PermissionTransferFourConst.value eye W u a set_ (Nat.le_add_right ..) ua
  have mult:=PermissionTransferFourPower.value W a F u (n.eval v) start eye x le_rfl (Nat.le_add_right ..) eyeval
    (PermissionGaussianRectangle.keep le_rfl _ _ _ s2 fv) ((below_view set_ start a u W s2 (Nat.le_add_right ..)).trans ua)
  have o:(one base).eval v=u:=rfl
  have f:(factorAt w base).eval v=F:=rfl
  have a_:(initial w base).eval v=a:=by change (factorAt w base).eval v+(w.times (.constant 4)).eval v=_;rw [f,Term.times_value];rfl
  have last:(output w base n).eval v=atSlot W a (n.eval v):=by
    change (initial w base).eval v+((w.times (.constant 4)).times n).eval v=_;rw [a_,Term.times_value,Term.times_value];rfl
  dsimp only
  simp only [program,Family.rows,PermissionTransferReturnedWord.seeded,PermissionTransferFourConst.printed,
    PermissionTransferFourPower.printed,o,f,a_,last,rows_append]
  refine ⟨?_,mult.2⟩;intro j hj
  have r0:j<b:=hj;have r1:j<F:=by dsimp [F,u];omega
  have r2:j<a:=r1.trans_le (Nat.le_add_right ..)
  exact (mult.1 j (r2.trans_le (Nat.le_add_right ..))).trans ((s2 j r2).trans ((s1 j r1).trans (s0 j r0)))

#print axioms computed
end Paper7.PermissionLucasPower
