import Paper7.BackdoorPhysicalMinimum
import Paper7.BackdoorPhysicalOriginalGenerated

namespace Paper7.QuadraticVerifier.BackdoorCount.OriginalCut
open Explicit Combined SharedCircuit TruthCNF SelectedIndex NativeDfsControl CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem minimum:∃D:Decider,∃i:Fin D.k,∃K e:ℕ,∀{g w:ℕ} (p:Program (Gate (Fin w)) g) (o:Fin g) (c:Fin g→Bool)
    (L:Rows w c) (A:Support (w+SelectedIndex.count c)) (S len:ℕ),Canonical p o c L→(occurrences L).length≤len→
    let W:=K*(S+w+SelectedIndex.count c+len+1)^e;let h:=Deepening.height L A
    ∃st:SearchState (w+SelectedIndex.count c),∃t,
      (st.1=true ↔ ∃B:Support (w+SelectedIndex.count c),B⊆A ∧ QuadraticLeaves p o c B) ∧
      (st.1=true → st.2⊆A ∧ QuadraticLeaves p o c st.2 ∧ st.2.card=h ∧
        ∀B:Support (w+SelectedIndex.count c),B⊆A → QuadraticLeaves p o c B → h≤B.card) ∧
      t≤searchCost L h st*W ∧ FileCall.Returns D i (Explicit.Original.input L A 0) (Fields.word (resultBits p o c st.1)) t W:=by
  obtain ⟨D,i,K,e,run_⟩:=Deepening.minimum_file;refine ⟨D,i,K*2^e,e,?_⟩
  intro g w p o c L A S len canon inc
  let N:=S+w+SelectedIndex.count c+len+1;let W:=(K*2^e)*N^e;let h:=Deepening.height L A
  have hi:h≤w+SelectedIndex.count c:=Deepening.height_le L A
  obtain ⟨st,t,valid,status,least,dt,out⟩:=run_ L A
  have fit:Explicit.Original.dimension L≤2*N:=by change w+SelectedIndex.count c+(SelectedIndex.count c+1)+(occurrences L).length+1≤2*(S+w+SelectedIndex.count c+len+1);omega
  have cap:K*(Explicit.Original.dimension L)^e≤W:=by
    have z:=Nat.mul_le_mul_left K (Nat.pow_le_pow_left fit e);rwa [Nat.mul_pow,←Nat.mul_assoc] at z
  have cost:3^h+charge L st=searchCost L h st:=by simp only [searchCost,Nat.min_eq_left hi,charge,trivial_mass]
  change t≤(3^h+charge L st)*(K*(Explicit.Original.dimension L)^e) at dt;rw [cost] at dt;rw [output p o c L canon st.1] at out
  refine ⟨st,t,status.trans (exists_congr fun B=>and_congr_right fun _=>allowed_iff p o c L canon B),?_,dt.trans (Nat.mul_le_mul_left _ cap),Branches.State.wider cap out⟩
  intro yes;have ok:=valid.2 yes;refine ⟨ok.1,(allowed_iff p o c L canon st.2).mp ok.2.2,least yes,?_⟩
  intro B sub good;by_contra! less;exact Deepening.before L A B.card less ⟨B,sub,le_rfl,(allowed_iff p o c L canon B).mpr good⟩

end Paper7.QuadraticVerifier.BackdoorCount.OriginalCut
#print axioms Paper7.QuadraticVerifier.BackdoorCount.OriginalCut.minimum

