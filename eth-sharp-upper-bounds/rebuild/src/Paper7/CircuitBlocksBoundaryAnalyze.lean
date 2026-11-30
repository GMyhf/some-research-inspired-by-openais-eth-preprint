import Paper7.CircuitBlocksBoundaryPins

namespace Paper7.CircuitBlocks.Boundary.Source
open SharedCircuit TruthCNF CircuitEncoding NativeBinary CircuitLanguages.Preparation
open QuadraticVerifier.RankReduction.Physical.GateQueries
open QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat

def afterGrid (a r c : Term k):=a.plus (r.times c)
theorem after_value (a r c : Term k) (v : Fin k→ℕ):(afterGrid a r c).eval v=a.eval v+r.eval v*c.eval v:=by
  change a.eval v+(r.times c).eval v=_;rw [Term.times_value]

def analyze (N W G K B A L H : Term k):Family k:=
  let U:=unitCount W G;let D:=afterGrid H U K;let F:=afterGrid D G U;let P:=afterGrid F U K
  .seq (matrix U K B L H) (.seq (dependencies N W G B A D) (.seq (recipients W G K U H D F) (pinGrid U K H F P)))

structure Analysis (O : Owners w g b) (p : Program (Gate (Fin w)) g) (m : ℤ→Bool) (h d f a : ℕ):Prop where
  owners:Board m h (w+g) b (realOwner O)
  reads:Board m d g (w+g) (valueAt p)
  clients:Board m f (w+g) b (foreign_ O p)
  pins:Board m a (w+g) b (pinned O p)

theorem analyzed (N W G K B A L H : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (O : Owners w g b) (p : Program (Gate (Fin w)) g)
    (wi:W.eval v=w) (gs:G.eval v=g) (bs:K.eval v=b) (cap:w+g≤2^B.eval v) (numbers:w+g≤N.eval v)
    (fits:A.eval v+g*(6+2*B.eval v)≤N.eval v) (suffix:L.eval v+(w+g)*B.eval v≤N.eval v) (space:N.eval v≤H.eval v)
    (raw:view m (A.eval v) (g*(6+2*B.eval v))=Code.block (B.eval v) (table p (fun _=>none)))
    (names:∀i<w+g,ExplicitAddress.numeric m (L.eval v+i*B.eval v) (B.eval v)=ownerName O i):
    let u:=unitCount W G;let D:=afterGrid H u K;let F:=afterGrid D G u;let P:=afterGrid F u K
    let out:=rows 0 m ((analyze N W G K B A L H).rows v)
    Analysis O p out (H.eval v) (D.eval v) (F.eval v) (P.eval v) ∧ agree (H.eval v) out m:=by
  let U:=unitCount W G;let D:=afterGrid H U K;let F:=afterGrid D G U;let P:=afterGrid F U K
  have u:U.eval v=w+g:=by change W.eval v+G.eval v=_;rw [wi,gs]
  have d:D.eval v=H.eval v+(w+g)*b:=by dsimp only [D];rw [after_value,u,bs]
  have f:F.eval v=D.eval v+g*(w+g):=by dsimp only [F];rw [after_value,u,gs]
  have a:P.eval v=F.eval v+(w+g)*b:=by dsimp only [P];rw [after_value,u,bs]
  let m1:=rows 0 m ((matrix U K B L H).rows v)
  let m2:=rows 0 m1 ((dependencies N W G B A D).rows v)
  let m3:=rows 0 m2 ((recipients W G K U H D F).rows v)
  let m4:=rows 0 m3 ((pinGrid U K H F P).rows v)
  obtain ⟨o1,k1⟩:=matrix_values U K B L H v m (ownerName O) (by rw [u];omega) (by rwa [u])
  have own1:Board m1 (H.eval v) (w+g) b (realOwner O):=by simpa only [u,bs,realOwner] using o1
  have raw1: view m1 (A.eval v) (g*(6+2*B.eval v))=Code.block (B.eval v) (table p (fun _=>none)):=
    (view_stable _ _ _ _ _ k1 (fits.trans space)).trans raw
  obtain ⟨e2,k2⟩:=queried N W G B A D v m1 p wi gs cap numbers fits (by rw [d];omega) raw1
  have dep2:Board m2 (D.eval v) g (w+g) (valueAt p):=by simpa only [←u,gs] using e2
  have own2:=own1.retain (by rw [d]) k2
  obtain ⟨c3,k3⟩:=recipients_written W G K U H D F v m2 (realOwner O) (valueAt p) rfl
    (by rw [u,bs,←d,f];omega) (by rw [gs,u,f]) (by rwa [u,bs]) (by rwa [gs,u])
  have clients:Board m3 (F.eval v) (w+g) b (foreign_ O p):=by simpa only [u,bs,wi,gs] using c3
  have own3:=own2.retain (by rw [←d,f];omega) k3
  have dep3:=dep2.retain (by rw [f]) k3
  obtain ⟨p4,k4⟩:=pins_written U K H F P v m3 (realOwner O) (foreign_ O p)
    (by rw [u,bs,←d,a,f];omega) (by rw [u,bs,a]) (by rwa [u,bs]) (by rwa [u,bs])
  have pins:Board m4 (P.eval v) (w+g) b (pinned O p):=by simpa only [u,bs] using p4
  simp only [analyze,Family.rows,rows_append]
  change Analysis O p m4 _ _ _ _ ∧ agree _ m4 m
  exact ⟨⟨own3.retain (by rw [←d,a,f];omega) k4,dep3.retain (by rw [←f,a];omega) k4,clients.retain (by rw [a]) k4,pins⟩,
    fun j hj=>(k4 j (by rw [a,f,d];omega)).trans ((k3 j (by rw [f,d];omega)).trans ((k2 j (by rw [d];omega)).trans (k1 j hj)))⟩

end Paper7.CircuitBlocks.Boundary.Source
#print axioms Paper7.CircuitBlocks.Boundary.Source.analyzed

