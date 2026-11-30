import Paper7.CircuitBlocksBoundaryAnalyze
import Paper7.CircuitBlocksBoundaryOriginal
import Paper7.CircuitBlocksBoundaryOrdinals

namespace Paper7.CircuitBlocks.Boundary.Source
open SharedCircuit TruthCNF
open CircuitLanguages.Relativized

def signalOrder:Signal w g≃Fin (w+g) where
  toFun s:=⟨addr s,addr_lt s⟩
  invFun:=unrank
  left_inv:=unrank_addr
  right_inv s:=Fin.ext (addr_unrank s)

def makePort (O : Owners w g b) (p : Program (Gate (Fin w)) g) (s : Signal w g) (h:exported O p s=true):(placement O p).Port:=
  match s with
  | .inl i=>.inl ⟨i,h⟩
  | .inr j=>.inr ⟨j,h⟩
theorem named_port (O : Owners w g b) (p : Program (Gate (Fin w)) g) (s : Signal w g) (h:exported O p s=true):
    signal O p (makePort O p s h)=s:=by cases s <;>rfl
theorem signal_inj (O : Owners w g b) (p : Program (Gate (Fin w)) g):Function.Injective (signal O p):=by
  intro q a h;cases q <;>cases a <;>simp_all [signal] <;>exact Subtype.ext h

abbrev ActivePair (O : Owners w g b) (p : Program (Gate (Fin w)) g):=
  {t:Signal w g×Fin b // pinned O p (addr t.1) t.2.val=true}
def asPair (O : Owners w g b) (p : Program (Gate (Fin w)) g) (q : (chain O p).Pin):ActivePair O p:=
  ⟨(signal O p q.1,(chain O p).block q),(port_correct O p q.1 _).mpr (order O p q.1 q.2).property⟩

theorem pairs_bijective (O : Owners w g b) (p : Program (Gate (Fin w)) g):Function.Bijective (asPair O p):=by
  constructor
  · rintro ⟨s,i⟩ ⟨t,j⟩ h
    have eq:signal O p s=signal O p t:=congrArg (fun a:ActivePair O p=>a.val.1) h
    obtain rfl:=signal_inj O p eq
    apply congrArg (fun k:Fin (extra O p s+1)=>(⟨s,k⟩:(chain O p).Pin))
    apply (order O p s).injective;apply Subtype.ext
    exact congrArg (fun a:ActivePair O p=>a.val.2) h
  · rintro ⟨⟨s,j⟩,on_⟩
    have mark:exported O p s=true:=by
      change pinned O p (addr s) j.val=true at on_
      rw [pin_correct,Bool.and_eq_true] at on_;exact on_.1
    let q:=makePort O p s mark
    have slot:j∈roster O p q:=(port_correct O p q j).mp (by rw [named_port];exact on_)
    let code:={k:Fin b // k∈roster O p q}
    let v:code:=⟨j,slot⟩
    refine ⟨⟨q,(order O p q).symm v⟩,Subtype.ext (Prod.ext (named_port O p s mark) ?_)⟩
    exact congrArg Subtype.val ((order O p q).apply_symm_apply v)

def pairOrder:Signal w g×Fin b≃Fin ((w+g)*b):=(Equiv.prodCongr signalOrder (.refl _)).trans finProdFinEquiv
theorem pair_value (s : Signal w g) (j : Fin b):(pairOrder (s,j)).val=addr s*b+j.val:=Ordinal.linear_value _ _
def flag (O : Owners w g b) (p : Program (Gate (Fin w)) g):=Ordinal.flat b (pinned O p)
def legalCells (O : Owners w g b) (p : Program (Gate (Fin w)) g):ActivePair O p≃{i:Fin ((w+g)*b) // flag O p i.val=true}:=
  Equiv.subtypeEquiv pairOrder (by rintro ⟨s,j⟩;rw [flag,pair_value,Ordinal.flat_cell])

def total (O : Owners w g b) (p : Program (Gate (Fin w)) g):=CompactRank.count (flag O p) ((w+g)*b)
noncomputable def pinOrder (O : Owners w g b) (p : Program (Gate (Fin w)) g):(chain O p).Pin≃Fin (total O p):=
  ((Equiv.ofBijective (asPair O p) (pairs_bijective O p)).trans (legalCells O p)).trans (Ordinal.numbering _ _)
theorem pin_number (O : Owners w g b) (p : Program (Gate (Fin w)) g) (q : (chain O p).Pin):
    (pinOrder O p q).val=CompactRank.count (flag O p) (addr (signal O p q.1)*b+((chain O p).block q).val):=by
  change CompactRank.count (flag O p) (pairOrder ((asPair O p q).val)).val=_
  rw [show (asPair O p q).val=(signal O p q.1,(chain O p).block q) from rfl,pair_value]
theorem pin_count (O : Owners w g b) (p : Program (Gate (Fin w)) g):total O p=interfaces O p:=by
  rw [←actual_pins,←Fintype.card_fin (total O p)];exact (Fintype.card_congr (pinOrder O p)).symm

end Paper7.CircuitBlocks.Boundary.Source
#print axioms Paper7.CircuitBlocks.Boundary.Source.pin_number
#print axioms Paper7.CircuitBlocks.Boundary.Source.pin_count

