import Paper7.CircuitFeedbackOriginalSearch
import Paper7.CircuitBlocksLocalVerdict

namespace Paper7.CircuitBlocks.Feedback.Evaluation
open SharedCircuit TruthCNF Boundary Boundary.Source Boundary.BlockEntry CircuitLanguages.Relativized
open Matrix

def visible (X:Cut w g):=CompactRank.count (encodedCut X) (w+g)
def privateBits (p:Graph w g) (X:Cut w g) (b:Option (Signal w g)) (n:ℕ):Bool:=
  if h:n<w then !X (.inl ⟨n,h⟩) && decide (label p X (.inl ⟨n,h⟩)=b) else false
def dimension (p:Graph w g) (X:Cut w g) (b:Option (Signal w g)):=CompactRank.count (privateBits p X b) w
theorem private_at (p:Graph w g) (X:Cut w g) (b:Option (Signal w g)) (i:Fin w):
    privateBits p X b i.val=true ↔ X (.inl i)=false ∧ label p X (.inl i)=b:=by simp [privateBits,i.isLt]

def named (X:Cut w g):{s:Signal w g//X s=true}≃{t:Fin (w+g)//encodedCut X t.val=true} where
  toFun s:=⟨signalOrder s.val,by change encodedCut X (addr s.val)=true;rw [encoded];exact s.property⟩
  invFun i:=⟨unrank i.val,by rw [←encoded X,addr_unrank];exact i.property⟩
  left_inv s:=Subtype.ext (unrank_addr _)
  right_inv i:=Subtype.ext (Fin.ext (addr_unrank _))

noncomputable def portOrder (p:Graph w g) (X:Cut w g):(splitGraph p X).Port≃Fin (visible X):=
  ((swapCut p X).trans (named X)).trans (Ordinal.numbering _ _)
noncomputable def inputOrder (p:Graph w g) (X:Cut w g) (b:Option (Signal w g)):
    (splitGraph p X).Priv b≃Fin (dimension p X b):=
  (Equiv.subtypeEquivRight (fun i=>(private_at p X b i).symm)).trans (Ordinal.numbering _ _)

theorem shape (p:Graph w g) (S:Finset (Signal w g)) (b:Option (Signal w g)):
    visible (mask S)=S.card ∧ dimension p (mask S) b=Fintype.card ((splitGraph p (mask S)).Priv b):=by
  let X:=mask S
  have first:Fintype.card {s:Signal w g//X s=true}=S.card:=by
    rw [Fintype.card_subtype];simp [X,mask]
  have names: Fintype.card ((splitGraph p X).Port)=Fintype.card {s:Signal w g//X s=true}:=Fintype.card_congr (swapCut p X)
  have ordered:=Fintype.card_congr (portOrder p X);rw [Fintype.card_fin] at ordered
  have priv:=Fintype.card_congr (inputOrder p X b);rw [Fintype.card_fin] at priv
  exact ⟨ordered.symm.trans (names.trans first),priv.symm⟩

def signalBit (X:Cut w g) (a:ℕ) (s:Signal w g):Bool:=
  pick (encodedCut X) (w+g) (digits _ a) (signalOrder s)
def privateBit (p:Graph w g) (X:Cut w g) (b:Option (Signal w g)) (r:ℕ) (i:Fin w):Bool:=
  pick (privateBits p X b) w (digits _ r) i

def assigned (p:Graph w g) (X:Cut w g) (a:ℕ) (t:(splitGraph p X).Port):Bool:=
  signalBit X a ((swapCut p X t).val)
def chosen (p:Graph w g) (X:Cut w g) (b:Option (Signal w g)) (r:ℕ) (i:(splitGraph p X).Priv b):Bool:=
  privateBit p X b r i.val
theorem port_digit (p:Graph w g) (X:Cut w g) (a:ℕ) (t:(splitGraph p X).Port):
    assigned p X a t=digits _ a (portOrder p X t):=by
  have flag:encodedCut X (signalOrder (swapCut p X t).val).val=true:=(named X (swapCut p X t)).property
  simp only [assigned,signalBit,pick,dif_pos flag];rfl
theorem input_digit (p:Graph w g) (X:Cut w g) (b:Option (Signal w g)) (r:ℕ) (i:(splitGraph p X).Priv b):
    chosen p X b r i=digits _ r (inputOrder p X b i):=by
  have flag:= (private_at p X b i.val).mpr i.property
  simp only [chosen,privateBit,pick,dif_pos flag];rfl

theorem off (X:Cut w g) (a:ℕ) (s:Signal w g) (hx:X s=false):signalBit X a s=false:=by
  have h:encodedCut X (signalOrder s).val=false:=(encoded X s).trans hx
  simp [signalBit,pick,h]
theorem inactive (p:Graph w g) (X:Cut w g) (b:Option (Signal w g)) (r:ℕ) (i:Fin w)
    (h:¬(X (.inl i)=false ∧ label p X (.inl i)=b)):privateBit p X b r i=false:=by
  have eq:¬privateBits p X b i.val=true:=fun hit=>h ((private_at ..).mp hit)
  simp only [privateBit,pick,dif_neg eq]

end Paper7.CircuitBlocks.Feedback.Evaluation
#print axioms Paper7.CircuitBlocks.Feedback.Evaluation.shape
#print axioms Paper7.CircuitBlocks.Feedback.Evaluation.port_digit
#print axioms Paper7.CircuitBlocks.Feedback.Evaluation.input_digit

