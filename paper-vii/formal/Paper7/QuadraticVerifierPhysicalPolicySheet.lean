import Paper7.QuadraticVerifierPhysicalPolicyFormat

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open SharedCircuit TruthCNF CircuitEncoding NativeBinary CircuitLanguages.Preparation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Cuboid Interpreter Flat

def sheet (G N dst : Term k):Grid k:=⟨dst,plus1 G,N,.constant 2⟩
def finish (G N dst : Term k):=dst.plus ((plus1 G).times (N.times (.constant 2)))
def format (G B S X F H A : Term k):Formula (k+3):=
  symbols G.up.up.up B.up.up.up S.up.up.up X.up.up.up F.up.up.up H.up.up.up A.up.up.up (tick k) (level k) (column k)
def paint (G B S X F H A N dst : Term k):Family k:=
  (Cuboid.table (sheet G N dst) (format G B S X F H A)).compile (finish G N dst)

theorem painted (G B S X F H A N D : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (p : Program (Gate (Fin w)) g) (xs : List Bool)
    (size:G.eval v=g) (len:S.eval v=xs.length)
    (srcSafe:X.eval v+xs.length≤D.eval v) (flagSafe:F.eval v+g≤D.eval v) (demandSafe:H.eval v+g*g≤D.eval v) (numsSafe:A.eval v+g*B.eval v≤D.eval v)
    (file:NativeBinary.view m (X.eval v) xs.length=xs) (ready:Prepared p m (B.eval v) (F.eval v) (H.eval v) (A.eval v)):
    let out:=rows 0 m ((paint G B S X F H A N D).rows v)
    (∀r<g+1,∀j<N.eval v,∀a<2,out (index (D.eval v) (N.eval v) 2 r j a)=cells xs (SelectedPolicy.cut p) (B.eval v) r j a) ∧ agree (D.eval v) out m:=by
  let K:=sheet G N D;let P:=format G B S X F H A;let Y:=cells xs (SelectedPolicy.cut p) (B.eval v)
  have cap:stop K v≤(finish G N D).eval v:=by change D.eval v+(plus1 G).eval v*(N.eval v*2)≤_;simp only [finish,Term.plus,Term.eval,Bin.eval,Term.times_value,le_rfl]
  have work:=independent K P v (finish G N D) m Y cap (by
    intro mem keep r hr j hj a ha
    have rr:r<g+1:=by change r<G.eval v+1 at hr;omega
    let u:=env v r j a;let b:=index (D.eval v) (N.eval v) 2 r j a
    have low:D.eval v≤b:=by unfold b index;omega
    have same:agree (D.eval v) mem m:=fun i hi=>(keep i hi).symm
    have data_:NativeBinary.view mem (X.eval v) xs.length=xs:=(view_stable _ _ _ _ _ same srcSafe).trans file
    have st:Prepared p mem (B.eval v) (F.eval v) (H.eval v) (A.eval v):=by
      constructor
      · intro i
        have h:=within (H.eval v) g g i.val i.val i.isLt i.isLt
        rw [same _ (by have:=i.isLt;omega),same _ (h.trans_le demandSafe)];exact ready.decisions i
      · intro i hi j hj;exact (same _ ((within _ _ _ _ _ hi hj).trans_le numsSafe)).trans (ready.numerals i hi j hj)
    obtain ⟨r_,j_,a_⟩:=Cuboid.selections v r j a
    have result:=cell_value G.up.up.up B.up.up.up S.up.up.up X.up.up.up F.up.up.up H.up.up.up A.up.up.up (tick k) (level k) (column k) u mem p xs b
      (by rwa [raised]) (by rwa [raised]) (r_ ▸ rr)
      (by rw [raised];exact srcSafe.trans low) (by rw [raised];exact flagSafe.trans low)
      (by rw [raised];exact demandSafe.trans low) (by rw [raised,raised];exact numsSafe.trans low)
      (by rwa [raised]) (by simpa only [u,raised] using st)
    simpa only [u,raised,r_,j_,a_] using result)
  exact ⟨fun r hr=>work.1 r (by change r<G.eval v+1;omega),work.2⟩

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy.painted

