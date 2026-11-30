import Paper7.AlgebraPermissionTransferSolver
import Paper7.AlgebraPermissionDivisionSignedMachine

/-! Every exact quotient on the actual Bareiss path is supplied by
one fixed physical bit machine, with a uniform bound that depends
only on the original array's minor width. Its inputs are explicitly
the numerator and the previous pivot from that very cell. -/
namespace Paper7.PermissionGaussianPhysicalCells
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionGaussianRun PermissionGaussianStep PermissionGaussianWidth
  PermissionDivisionSignedRows PermissionDivisionSign

def bits (W:ℕ):ℕ:=2*W+2

def Cell (w fee:ℕ) (x y z:ℤ):Prop:=
  let f:=RawFamily.file (fun _:Fin 1=>w) (data_ w x y)
  ∃t,t≤fee ∧ let R:=WordSimulation.MultiTape.run (RawFamily.machine family (by decide)) (RawFamily.boot family (by decide) f) t
    let out:=fun j=>R.tape (RawFamily.memory family) j 0
    view out (result w) w=BitStream.low w z.natAbs [] ∧ out (sign w)=neg z ∧
      view out (rest w) w=BitStream.low w 0 [] ∧
      (RawFamily.machine family (by decide)).table.get (WordSimulation.MultiTape.code (WordSimulation.MultiTape.read R))=none

theorem length (w:ℕ) (x y:ℤ):
    (RawFamily.file (fun _:Fin 1=>w) (data_ w x y)).length=3*w+3:=by
  simp [RawFamily.file,RawFamily.header,data_,BitStream.low_length];omega

def Every (w fee:ℕ):(n:ℕ)→Table n→ℤ→Prop
  | 0,_,_=>True
  | n+1,V,d=>∀r,pivotRow (get V)=some r→let B:=moved (get V) r
    (∀i j,Cell w fee (numerator B i j) d (step B d i j)) ∧
      Every w fee n (pack (step B d)) (B 0 0)

theorem limit {z:ℤ} (hz:|z|≤(2:ℤ)^p) (hp:p<w):z.natAbs<2^w:=by
  rw [Int.abs_eq_natAbs] at hz
  exact (show z.natAbs≤2^p by exact_mod_cast hz).trans_lt (Nat.pow_lt_pow_right (by decide) hp)

theorem available:∃C e:ℕ,∀W n (V:Table n) (d:ℤ),d≠0→Safe W n V d→
    Every (bits W) (C*(3*bits W+4)^e) n V d:=by
  obtain ⟨C,e,exec_⟩:=PermissionDivisionSignedMachine.physical
  refine ⟨C,e,?_⟩;intro W n
  induction n with
  | zero=>intro _ _ _ _;trivial
  | succ n ih=>
    intro V d hd safe_ r pick
    let B:=moved (get V) r
    have hp:B 0 0≠0:=by rw [show B 0 0=get V r 0 from leading ..];exact some_row pick
    obtain ⟨temp,nxt⟩:=safe_.2.2 r pick
    refine ⟨?_,ih _ _ hp nxt⟩
    intro i j
    have t:=temp i j
    obtain ⟨k,hk,_,mag,sign_,zero_,stop⟩:=exec_ (bits W) (numerator B i j) d hd t.1
      (limit t.2 (by unfold bits;omega)) (limit safe_.1 (by unfold bits;omega))
    rw [length] at hk
    exact ⟨k,hk,mag,sign_,zero_,stop⟩

#print axioms available
end Paper7.PermissionGaussianPhysicalCells
