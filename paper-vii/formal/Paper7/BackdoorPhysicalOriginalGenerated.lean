import Paper7.BackdoorPhysicalOriginalEquations

namespace Paper7.QuadraticVerifier.BackdoorCount.OriginalCut
open Explicit Combined SharedCircuit TruthCNF SelectedIndex CircuitLanguages CircuitLanguages.Preparation NativeDfsControl ReductionLanguages

def Correct {g w:ℕ} (p:Program (Gate (Fin w)) g) (o:Fin g) (c:Fin g→Bool) (A:Support (w+SelectedIndex.count c)) (b:ℕ) (st:SearchState (w+SelectedIndex.count c)):Prop:=
  (st.1=true ↔ ∃B:Support (w+SelectedIndex.count c),B⊆A ∧ B.card≤b ∧ QuadraticLeaves p o c B) ∧
    (st.1=true → st.2⊆A ∧ st.2.card≤b ∧ QuadraticLeaves p o c st.2)
def searchCost (L:BackdoorCount.Input n r) (b:ℕ) (st:SearchState n):ℕ:=3^(min b n)+(if st.1 then Branches.mass L st.2 else 1)
theorem original_file:∃D:Decider,∃i:Fin D.k,∃K e:ℕ,∀{g w:ℕ} (p:Program (Gate (Fin w)) g) (o:Fin g) (c:Fin g→Bool)
    (L:Rows w c) (A:Support (w+SelectedIndex.count c)) (b S len:ℕ),
    Canonical p o c L→(occurrences L).length≤len→let W:=K*(S+w+SelectedIndex.count c+len+1)^e
    ∃st:SearchState (w+SelectedIndex.count c),∃t,Correct p o c A b st ∧ t≤searchCost L b st*W ∧
      FileCall.Returns D i (Explicit.Original.input L A b) (Fields.word (resultBits p o c st.1)) t W:=by
  obtain ⟨D,i,K,e,run_⟩:=Combined.original_count
  refine ⟨D,i,K*2^e,e,?_⟩;intro g w p o c L A b S len canon inc
  let N:=S+w+SelectedIndex.count c+len+1;let W:=(K*2^e)*N^e
  obtain ⟨st,t,valid,clock,file⟩:=run_ L A b
  have fit:Explicit.Original.dimension L≤2*N:=by change w+SelectedIndex.count c+(SelectedIndex.count c+1)+(occurrences L).length+1≤2*(S+w+SelectedIndex.count c+len+1);omega
  have cap:K*(Explicit.Original.dimension L)^e≤W:=by
    have h:=Nat.mul_le_mul_left K (Nat.pow_le_pow_left fit e);rwa [Nat.mul_pow,←Nat.mul_assoc] at h
  have status:Correct p o c A b st:=by
    constructor
    · apply valid.1.trans;exact exists_congr fun B=>and_congr_right fun _=>and_congr_right fun _=>allowed_iff p o c L canon B
    · intro y;have h:=valid.2 y;exact ⟨h.1,h.2.1,(allowed_iff p o c L canon st.2).mp h.2.2⟩
  have amount:3^(min b (w+SelectedIndex.count c))+charge L st=searchCost L b st:=by simp only [charge,trivial_mass,searchCost]
  rw [amount] at clock;rw [output p o c L canon st.1] at file
  exact ⟨st,t,status,clock.trans (Nat.mul_le_mul_left _ cap),Branches.State.wider cap file⟩

theorem generated (G:Decider) (a:Fin G.k):∃D:Decider,∃i:Fin D.k,∃K e:ℕ,∀{g w:ℕ} (p:Program (Gate (Fin w)) g) (o:Fin g) (c:Fin g→Bool)
    (x:ReductionLanguages.Input) (L:Rows w c) (A:Support (w+SelectedIndex.count c)) (b S len T Z:ℕ),
    Canonical p o c L→(occurrences L).length≤len→FileCall.Returns G a x (Explicit.Original.input L A b) T Z→
    let W:=K*(S+w+SelectedIndex.count c+len+1)^e
    ∃st:SearchState (w+SelectedIndex.count c),∃t,Correct p o c A b st ∧ t≤T+1+searchCost L b st*W ∧
      FileCall.Returns D i x (Fields.word (resultBits p o c st.1)) t (max Z W):=by
  obtain ⟨D,i,K,e,run_⟩:=original_file
  refine ⟨call G a D,Preparation.slot a i,K,e,?_⟩;intro g w p o c x L A b S len T Z canon small src
  obtain ⟨st,u,yes,paid,result⟩:=run_ p o c L A b S len canon small
  obtain ⟨t,time,complete_⟩:=FileCall.executed G a D i _ _ _ T u Z _ src result
  exact ⟨st,t,yes,by omega,complete_⟩

end Paper7.QuadraticVerifier.BackdoorCount.OriginalCut
#print axioms Paper7.QuadraticVerifier.BackdoorCount.OriginalCut.generated

