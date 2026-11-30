import Paper7.WilliamsIKWDerandomization
import Paper7.WilliamsIKWDiagonalOriginal

/-! The original polynomial-size C1 SAT premise conflicts with universal
polynomial decision circuits whenever the sparse-check protocol is supplied
for the concrete diagonal language. The protocol construction is independent
of the physical simulation and reconstruction in this transfer theorem. -/
noncomputable section
namespace Paper7.WilliamsIKW
open Filter ReductionLanguages CircuitLanguages CircuitLanguages.Preparation CountCompiler
open WilliamsHierarchy WilliamsCertificate CircuitEncoding
open NativeDfsControl NativeDfsControl.Files Generator
theorem clock_fits (M:WilliamsHierarchy.Program) (ad:Word) (x:Fin n→Bool) (K:ℕ) (large:K≤n):
    let raw:=Files.pair ad (List.ofFn x)
    2^(K*(raw.length+1)^5)≤Universal.space 6 (Files.pair M.file raw).length:=by
  dsimp only;let y:=Files.pair ad (List.ofFn x)
  have len:n≤y.length:=by simp only [y,NativeDfsLeaf.Product.pair_size,List.length_ofFn];omega
  have all_:y.length≤(Files.pair M.file y).length:=by simp only [NativeDfsLeaf.Product.pair_size];omega
  apply Nat.pow_le_pow_right Nat.zero_lt_two
  calc K*(y.length+1)^5≤(y.length+1)*(y.length+1)^5:=Nat.mul_le_mul_right _ ((large.trans len).trans (Nat.le_succ _))
       _=(y.length+1)^6:=(pow_succ' ..).symm
       _≤_:=(Nat.pow_le_pow_left (Nat.add_le_add_right all_ 1) 6)
theorem incompatible (G:ExactWidth.PolynomialCircuits) (collapse:smallCircuits)
    (protocols:∀L:Language,EXP L→Nonempty (Protocol L)):False:=by
  obtain ⟨q,advised⟩:=Universal.sixth_power collapse
  obtain ⟨L,exp,hard⟩:=Diagonal.diagonal q
  obtain ⟨R⟩:=protocols L exp
  obtain ⟨p,A,pos,V,source⟩:=detectable G
  obtain ⟨K,d,good⟩:=correctness collapse p A pos V R
  let S:=R.shape;let k:=Rates.k S
  obtain ⟨lang,clock,M,dec,run_⟩:=Generator.simulation p A k S pos V R.verifier
  obtain ⟨C,fee⟩:=Rates.advice_bound p A S
  have ready:∀ᶠn:ℕ in atTop,(∀u:Word,u.length=n→Budget p A k S (Rates.setup p A S u)) ∧
    (∀T:Circuit (Fin n),circuitAt L n T→(n+1)^q<T.gates) ∧ clock≤n ∧
    (∀ad:Word,ad.length≤C*(n+1)→∃T:Circuit (Fin n),T.gates≤(n+1)^q ∧ ∀x:Fin n→Bool,
      let raw:=Files.pair ad (List.ofFn x)
      T.eval x=true↔M.acceptsWithin (Fields.word raw) (Universal.space 6 (Files.pair M.file raw).length)):=by
    filter_upwards [Rates.valid p A pos S,hard,eventually_ge_atTop clock,advised M C] with n a b c e
    exact ⟨a,b,c,e⟩
  obtain ⟨N,suffices_⟩:=eventually_atTop.mp ready
  obtain ⟨u,large,present,resistant⟩:=source K d N
  obtain ⟨budget,lower,time,small⟩:=suffices_ u.length large
  let h:=Rates.setup p A S u;let b:=budget u rfl
  obtain ⟨T,cost,computes⟩:=small h.advice (fee u)
  apply (not_lt_of_ge cost)
  apply lower T;intro x
  let r:Question p A k S:=⟨h,b,x⟩
  have legal:=clock_fits M h.advice x clock time
  have exact_:=largerClock M lang (fun n=>2^(clock*(n+1)^5)) dec (Fields.word r.raw)
    (Universal.space 6 (Files.pair M.file r.raw).length) legal
  exact (computes x).trans (exact_.trans ((run_ r).trans (good u present resistant b x)))
theorem transfer (G:ExactWidth.PolynomialCircuits)
    (protocols:smallCircuits→∀L:Language,EXP L→Nonempty (Protocol L)):
    ∃L:Language,NEXP L ∧ ¬Ppoly L:=by
  classical
  by_contra! fails
  exact incompatible G fails (protocols fails)
end Paper7.WilliamsIKW
#print axioms Paper7.WilliamsIKW.incompatible
#print axioms Paper7.WilliamsIKW.transfer
