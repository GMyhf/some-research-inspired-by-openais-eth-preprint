import Paper7.NativeMersenneBareReader

/-! All public parameter selectors run on the actual finite binary
source; the ensuing cubic-length search grid is paid for by the charged
explicit edge count and initial precision. -/
noncomputable section
namespace Paper7.NativeMersenne.Reader
open NativePhysicalSlots.Stream NativePhysicalSlots.File PermissionBareRecordRelation
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Public NativeBinary CircuitLanguages
open Machine Interpreter Flat
open scoped Polynomial

theorem recovery (s p:ℕ) (m:ℤ→Bool) (C:ℕ)
    (grid:Powers m (limitT.eval (v2 s p)) (limitT.eval (v2 s p)) C):
    let U:=Scale.limit (Scale.edges s) p
    text_ U m C root (v2 s p)=text_ U m C spelling (v7 s p):=by
  let M:=Scale.edges s;let U:=Scale.limit M p;let a:=Scale.a s;let K:=Scale.side s;let B:=Scale.allPackets s
  change text_ U m C root (v2 s p)=_
  obtain ⟨large,size_,positive,half_,aSmall,sk,bs,hs,pw,tw,exactH⟩:=Scale.root_sizes s p
  have limit_:limitT.eval (v2 s p)=U:=limit_value M p
  have l3:limitT.up.eval (v3 s p)=U:=(Term.lifted ..).trans limit_
  have l4:limitT.up.up.eval (v4 s p)=U:=(Term.lifted ..).trans l3
  have fresh:0<Scale.side s:=Nat.two_pow_pos _
  have tight:2*(Scale.side s/2)=Scale.side s:=by
    rw [←half_,←pow_succ',Nat.sub_add_cancel (by omega)];rfl
  have hbound:Scale.height s<U:=by dsimp only [U,M,Scale.limit];nlinarith only [hs,Nat.zero_le ((Scale.edges s)^2)]
  have wstep:=choose_width limitT limitT (.var 0) dimension (v2 s p) m C grid (limit_ ▸ large)
  rw [limit_] at wstep
  change text_ U m C root (v2 s p)=text_ U m C dimension (v3 s p) at wstep
  have astep:text_ U m C dimension (v3 s p)=text_ U m C half (v4 s p):=by
    apply equality _ _ _ _ _ _ _ _ aSmall
    intro j;simp only [Machine.inc,Machine.mult,Term.plus,Term.times_value,Term.eval,Bin.eval,last_value]
    change 65536*j+1=M.size ↔ j=a
    change (Scale.edges s).size=65536*(Scale.a s)+1 at size_
    dsimp only [M,a];omega
  have exponent_:((Term.var (k:=4) 3).minus (.constant 1)).eval (v4 s p)=a-1:=rfl
  have powstep:=choose_power limitT.up.up limitT.up.up ((Term.var 3).minus (.constant 1)) scanB (v4 s p) m C
     (by rw [l4,←limit_];exact grid)
     (by rw [exponent_,l4];exact (Nat.sub_le _ _).trans aSmall.le)
     (by rw [l4,exponent_,half_];exact (Nat.div_le_self _ _).trans_lt (sk.trans_lt large))
  rw [l4,exponent_,half_] at powstep
  change text_ U m C half (v4 s p)=text_ U m C scanB (v5 s p) at powstep
  have bstep:text_ U m C scanB (v5 s p)=text_ U m C scanH (v6 s p):=by
    apply equality _ _ _ _ _ _ _ _ (bs.trans_lt large)
    intro j;simp only [Machine.twice,Term.times_value,Term.eval,last_value]
    change j*(2*(Scale.side s/2))=Scale.edges s ↔ j=Scale.allPackets s
    rw [tight,←(Scale.counts s).2,Nat.mul_left_inj fresh.ne']
  have hstep:text_ U m C scanH (v6 s p)=text_ U m C spelling (v7 s p):=by
    apply equality _ _ _ _ _ _ _ _ hbound
    intro j;simp only [Machine.mult,Term.times_value,Term.eval,last_value]
    change Scale.a s*j=6*Scale.edges s ↔ j=Scale.height s
    rw [exactH,Nat.mul_right_inj positive.ne']
  exact wstep.trans (astep.trans (powstep.trans (bstep.trans hstep)))

theorem reformatted:
    ∃D:ReductionLanguages.Decider,∃o:Fin D.k,∃F:ReductionLanguages.Input→ReductionLanguages.Input,∃A d:ℕ,
      Preparation.PrintsWithin D o F (fun N=>A*(N+1)^d) ∧ ∀(s p:ℕ) (records:List Bool),
      F (RawFamily.binarySource (by decide:2≤252) (v2 s p) records)=
        RawFamily.binarySource (by decide:6≤252) (dims s p 1 0)
          (payload (Polynomial.X:TruncatedProbeMenu.Base[X]) Polynomial.monic_X (n:=0) Polynomial.natDegree_X (Scale.width s p) 1):=by
  obtain ⟨D,o,F,A,d,printer,run⟩:=physical (by decide:2≤252) (PermissionExposedPublicPowers.family limitT limitT) root limitT (PermissionExposedPublicPowers.top limitT limitT)
  refine ⟨D,o,F,A,d,printer,?_⟩;intro s p records
  let v:=v2 s p;let m:=rows 0 (memory records) ((PermissionExposedPublicPowers.family limitT limitT).rows v)
  have lim:limitT.eval v=Scale.limit (Scale.edges s) p:=limit_value .. 
  have pos:0<limitT.eval v:=by rw [lim];unfold Scale.limit;omega
  have grid:=(power_grid limitT limitT v (memory records)).1
  have yes:=run v records pos;rw [lim] at yes
  let cap:=(PermissionExposedPublicPowers.top limitT limitT).eval v
  have data:=yes.trans ((recovery s p m cap grid).trans (header s p m cap))
  exact (Fields.word_bits _).symm.trans ((congrArg Fields.word data).trans (Fields.word_bits _))

end Paper7.NativeMersenne.Reader
#print axioms Paper7.NativeMersenne.Reader.reformatted
