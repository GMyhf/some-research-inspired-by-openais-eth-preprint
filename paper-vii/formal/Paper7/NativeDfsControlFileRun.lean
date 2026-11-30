import Paper7.NativeDfsControlInvocation

/-! One fixed physical replay device takes the actual standard-file
bits from a saved caller region, enters its real callee, and returns
both result lanes. The caller supplies only the proven space bound
for this internal page. Elapsed time is absent from its space. -/
namespace Paper7.NativeDfsControl.Slice
open WordSimulation.MultiTape UniformTableau CounterCode.Stmt.Emitter Interpreter Flat
open QuadraticVerifier.RankReduction.Physical.Walsh QuadraticVerifier.RankReduction.Physical.Walsh.Replay
open ReductionLanguages

theorem file_run (D:Decider) (o:Fin D.k) (src a n R d K:Term h):∃A e:ℕ,
    ∀(v:Fin h→ℕ) (N:ℕ),(∀i,v i≤N)→∀(x:Fin (n.eval v)→Bool) (m:ℤ→Bool) (t:ℕ),
    m 0=false→m 1=true→src.eval v+n.eval v≤a.eval v→
    (∀i:Fin (n.eval v),m (src.eval v+i.val:ℕ)=x i)→1<d.eval v→
    d.eval v+2*K.eval v≤a.eval v→K.eval v≤R.eval v+1→
    (let C:=D.initial ⟨n.eval v,x⟩;Contained D.machine C t (R.eval v) ∧ D.stopped (run D.machine C t))→
    ∃time≤(t+2)*(A*(N+1)^e),∃out,
      let S:=run D.machine (D.initial ⟨n.eval v,x⟩) t
      Outcome (invocation D o src a n R d K) v m time (A*(N+1)^e) out ∧
      out 1=false ∧ content ((frameStart a n).eval v) ((window (.constant 0) R).eval v) out (-(R.eval v:ℤ)) S ∧
      Delivered S o out (d.eval v) (K.eval v) ∧
      ∀j:ℕ,1<j→j<a.eval v→(j<d.eval v ∨ d.eval v+2*K.eval v≤j) → out j=m j:=by
  let F:=invocation D o src a n R d K
  obtain ⟨A,e,real⟩:=uniform F;refine ⟨A,e,?_⟩
  intro v N bound x m t fresh_ init free bits low room width spec
  let C:=D.initial ⟨n.eval v,x⟩
  obtain ⟨space,stopped⟩:=spec
  obtain ⟨p,pt,live,done_,eq_⟩:=first_positive D.machine C t stopped
  let W:=(window (.constant 0) R).eval v
  have nW:W=2*R.eval v+1:=by rw [show W=2*R.eval v+0+1 from window_value ..]
  have inside (u:ℕ) (hu:u≤p+1):Visible (-(R.eval v:ℤ)) W (run D.machine C u):=by
    intro i
    have h:-(R.eval v:ℤ)≤(run D.machine C u).head i ∧ (run D.machine C u).head i≤(R.eval v:ℤ):=by
      by_cases within:u≤t
      · exact space u within i
      · rw [show u=p+1 by omega,eq_];exact space t le_rfl i
    rw [nW];exact visit _ _ h.1 h.2
  have evaluate (j:ℕ) (hj:j≤p):=persisted D o src a n R d K v m x j init free bits low room width (fun z hz=>inside z (by omega))
  have again (j:ℕ) (hj:j<p):iterateRows (F.rows v) m (j+1) 0=false:=by
    rw [(evaluate j hj.le).2.2.1]
    cases hit:D.machine.table[code (read (run D.machine C (j+1)))] with
    | none=>exact False.elim (live j hj hit)
    | some a=>rfl
  have last:=evaluate p le_rfl
  have end_:iterateRows (F.rows v) m (p+1) 0=true:=by rw [last.2.2.1,show D.machine.table[code (read (run D.machine C (p+1)))]=none from done_];rfl
  obtain ⟨T,price,actual⟩:=real v N bound p m fresh_ again end_
  rw [←eq_]
  exact ⟨T,price.trans (Nat.mul_le_mul_right _ (by omega)),_,actual,last.1,last.2.1,last.2.2.2.1,last.2.2.2.2⟩
end Paper7.NativeDfsControl.Slice
#print axioms Paper7.NativeDfsControl.Slice.file_run
