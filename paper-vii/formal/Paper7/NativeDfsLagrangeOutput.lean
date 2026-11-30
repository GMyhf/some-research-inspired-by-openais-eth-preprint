import Paper7.NativeDfsLagrangeSeed
import Paper7.AlgebraPermissionExposedSliceFile

/-! One ordinary machine consumes the original sample vector file
and the defining coefficients and returns every retained coefficient
as a contiguous little-endian ring array in increasing degree order. -/
noncomputable section
namespace Paper7.NativeDfsLagrange
open NativeBinary FinitePrecision NativeDfsRing WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
open PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial PermissionCoordinateInput Polynomial
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Polynomial

def process (w ell n N d:Term h):Family h:=
  let e:=offset n 1
  .seq (prepare w ell n N) (kernel N d w ell e (tableAt w ell e N) (bankAt w ell e N))
def startAt (w ell n N d:Term h):Term h:=
  let e:=offset n 1
  placeT (NativeJetStore.sizeT w ell e) (bankAt w ell e N) (atT N d (prev N) (offset N 1) (.constant 1))
def span (w ell n d:Term h):Term h:=(NativeJetStore.sizeT w ell (offset n 1)).times d

theorem gather (w ell e N a:ℕ) (m:ℤ→Bool) (x:ℕ→ℕ→ℕ→Word w)
    (got:∀j<N,view m (a+NativeJetStore.size w ell e*j) (NativeJetStore.size w ell e)=xBlock w ell e (x j)):
    view m a (NativeJetStore.size w ell e*N)=vectors w ell e N x:=by
  let S:=NativeJetStore.size w ell e
  induction N with
  | zero=>simp only [Nat.mul_zero,view,vectors,List.range_zero,List.flatMap_nil]
  | succ k ih=>
    have old:=ih (fun i hi=>got i (by omega));have last:=got k (Nat.lt_succ_self _)
    rw [Nat.mul_succ,view_append,old,last]
    simp only [vectors,List.range_succ,List.flatMap_append,List.flatMap_singleton]

theorem output (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (deg:f.natDegree=n+1)
    [Fact (Irreducible (f.map PermissionCoordinateUnramified.red))]
    (wt lt nt N d:Term h) (v:Fin h→ℕ) (dim:nt.eval v=n) (room:N.eval v≤2^(n+1)) (hn:0<N.eval v)
    (hw:0<wt.eval v) (hl:0<lt.eval v) (y:ℕ→AlgebraWord f (wt.eval v) (lt.eval v)):
    let K:=N.eval v;let p:=NativeProbes.interpolate (fun i:Fin K=>NativeDfsProbe.node f (n+1) (wt.eval v) (lt.eval v) i.val) (fun i=>y i.val)
    let m:=memory (source f hm deg K y);let out:=rows 0 m ((process wt lt nt N d).rows v)
    view out ((startAt wt lt nt N d).eval v) ((span wt lt nt d).eval v)=
      vectors (wt.eval v) (lt.eval v) (n+1) (d.eval v) (fun j=>array f hm deg (p.coeff j)):=by
  let e:=offset nt 1;let t:=tableAt wt lt e N;let b:=bankAt wt lt e N
  let K:=N.eval v;let W:=wt.eval v;let L:=lt.eval v;let D:=d.eval v;let E:=n+1;let S:=NativeJetStore.size W L E
  let x:=NativeDfsProbe.node f E W L;let m:=memory (source f hm deg K y)
  let mid:=rows 0 m ((prepare wt lt nt N).rows v);let out:=rows 0 mid ((kernel N d wt lt e t b).rows v)
  have en:e.eval v=E:=congrArg (·+1) dim
  have ss:(NativeJetStore.sizeT wt lt e).eval v=S:=by simp only [NativeJetStore.sizeT,Term.times_value,en];rfl
  have b_:b.eval v=t.eval v+W*(E*E*E):=by change t.eval v+(wt.times ((e.times e).times e)).eval v=_;simp only [Term.times_value,en];rfl
  have init:=seeded f hm deg wt lt nt N d v dim room y
  have calc_:=results f hm deg N d wt lt e t b v en hn hw hl x y
    (NativeDfsProbe.separated f hm deg W L K hw hl room) mid (b_ ▸ le_rfl) init.1 init.2
  have cap:(span wt lt nt d).eval v=S*D:=by change ((NativeJetStore.sizeT wt lt e).times d).eval v=_;rw [Term.times_value,ss]
  let A:=place S (b.eval v) (addr K D (K-1) (K+1) 1)
  have aa:(startAt wt lt nt N d).eval v=A:=by
    change b.eval v+((NativeJetStore.sizeT wt lt e).times (atT N d (prev N) (offset N 1) (.constant 1))).eval v=_
    rw [Term.times_value,ss,location];rfl
  have join_:rows 0 m ((process wt lt nt N d).rows v)=out:=by rw [process,Family.rows,rows_append]
  dsimp only;rw [show rows 0 (memory (source f hm deg (N.eval v) y)) ((process wt lt nt N d).rows v)=out from join_,aa,cap]
  apply gather;intro j hj
  have at_ : A+S*j=place S (b.eval v) (addr K D (K-1) (K+1) (j+1)):=by dsimp [A,place,addr];ring
  rw [at_];exact NativeJetArrayFile.represented f hm deg out _ _ (calc_.2 j hj)

@[irreducible] def device:Family 5:=process (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
def startFile:Term 5:=startAt (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
def outputSize:Term 5:=span (.var 0) (.var 1) (.var 2) (.var 4)

theorem ordinary:∃M:Decider,∃o:Fin M.k,∃g:Input→Input,∃C a:ℕ,PrintsWithin M o g (fun n=>C*(n+1)^a) ∧
    ∀(f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) (n:ℕ) (deg:f.natDegree=n+1) (_ir:Fact (Irreducible (f.map PermissionCoordinateUnramified.red)))
      (w ell N d:ℕ) (_hw:0<w) (_hl:0<ell) (_hn:0<N) (_room:N≤2^(n+1)) (y:ℕ→AlgebraWord f w ell),
      let p:=NativeProbes.interpolate (fun i:Fin N=>NativeDfsProbe.node f (n+1) w ell i.val) (fun i=>y i.val)
      let xs:=source f hm deg N y
      Fields.bits (g (RawFamily.binarySource (by decide:5≤252) ![w,ell,n,N,d] xs))=
        vectors w ell (n+1) d (fun j=>array f hm deg (p.coeff j)):=by
  obtain ⟨M,o,g,C,a,fee,exec_⟩:=PermissionExposedSliceFile.ordinary device (by decide) startFile outputSize
  refine ⟨M,o,g,C,a,fee,?_⟩;intro f hm n deg inst w ell N d hw hl hn room y
  letI:Fact (Irreducible (f.map PermissionCoordinateUnramified.red)):=inst
  let v:Fin 5→ℕ:=![w,ell,n,N,d]
  have done_:=exec_ v (source f hm deg N y)
  rw [device] at done_
  exact done_.trans (output f hm deg (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) v rfl room hn hw hl y)
end Paper7.NativeDfsLagrange
#print axioms Paper7.NativeDfsLagrange.ordinary
