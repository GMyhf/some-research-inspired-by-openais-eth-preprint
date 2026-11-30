import Paper7.CircuitBlocksBoundaryEndpoints

namespace Paper7.CircuitBlocks.Boundary.BlockEntry
open Source SharedCircuit TruthCNF CircuitLanguages.Relativized

abbrev marks (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b):ℕ→Bool:=fun i=>pinned O p i j.val
def hiddenBit (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b) (u:ℕ):Bool:=realOwner O u j.val && !pinned O p u j.val
def arity (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b):=CompactRank.count (marks O p j) (w+g)
def hidden (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b):=CompactRank.count (hiddenBit O p j) w

theorem private_bit (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b) (i:Fin w):
    hiddenBit O p j i.val=true ↔ (placement O p).exportInput i=false ∧ (placement O p).inputOwner i=j:=by
  let s:Signal w g:=.inl i
  change (realOwner O (addr s) j.val && !pinned O p (addr s) j.val)=true ↔ exported O p s=false ∧ producer O s=j
  rw [realOwner,name_at,pin_correct]
  by_cases eq:producer O s=j
  · simp [eq]
  · have ne:(producer O s).val≠j.val:=fun h=>eq (Fin.ext h)
    simp [eq,ne]

noncomputable def privateOrder (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b):
    (placement O p).Priv j≃Fin (hidden O p j):=
  (Equiv.subtypeEquivRight (fun i=>(private_bit O p j i).symm)).trans (Ordinal.numbering _ _)

def atBlock (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b) (q:(chain O p).incidence j):
    {i:Fin (w+g)//marks O p j i.val=true}:=by
  let a:=asPair O p q.val
  have own:((chain O p).block q.val)=j:=q.property
  refine ⟨signalOrder (signal O p q.val.1),?_⟩
  exact (congrArg (fun k:Fin b=>pinned O p (addr (signal O p q.val.1)) k.val=true) own).mp a.property

theorem atBlock_bijective (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b):Function.Bijective (atBlock O p j):=by
  constructor
  · intro a z eq
    have sig:(signal O p a.val.1)=(signal O p z.val.1):=signalOrder.injective (congrArg Subtype.val eq)
    apply Subtype.ext;apply (pairs_bijective O p).injective;apply Subtype.ext;apply Prod.ext sig;exact a.property.trans z.property.symm
  · rintro ⟨i,hit⟩
    let s:Signal w g:=signalOrder.symm i
    have name_:addr s=i.val:=congrArg Fin.val (signalOrder.apply_symm_apply i)
    let pair:ActivePair O p:=⟨(s,j),by rw [name_];exact hit⟩
    obtain ⟨q,eq⟩:=(pairs_bijective O p).surjective pair
    have own:(chain O p).block q=j:=congrArg (fun a:ActivePair O p=>a.val.2) eq
    have sig:signal O p q.1=s:=congrArg (fun a:ActivePair O p=>a.val.1) eq
    refine ⟨⟨q,own⟩,Subtype.ext ?_⟩;change signalOrder (signal O p q.1)=i;rw [sig];exact signalOrder.apply_symm_apply i

noncomputable def portOrder (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b):
    (chain O p).incidence j≃Fin (arity O p j):=
  (Equiv.ofBijective (atBlock O p j) (atBlock_bijective O p j)).trans (Ordinal.numbering _ _)

theorem port_rank (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b) (q:(chain O p).incidence j):
    (portOrder O p j q).val=CompactRank.count (marks O p j) (addr (signal O p q.val.1)):=rfl
theorem private_rank (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b) (i:(placement O p).Priv j):
    (privateOrder O p j i).val=CompactRank.count (hiddenBit O p j) i.val.val:=rfl

theorem dimensions (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b):
    Fintype.card ((chain O p).incidence j)=arity O p j ∧ Fintype.card ((placement O p).Priv j)=hidden O p j:=by
  classical
  exact ⟨(Fintype.card_congr (portOrder O p j)).trans (Fintype.card_fin _),
    (Fintype.card_congr (privateOrder O p j)).trans (Fintype.card_fin _)⟩

theorem physical_order (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b) (q z:(chain O p).incidence j)
    (less:(portOrder O p j q).val<(portOrder O p j z).val):
    (edgeId O p (.inl q.val,false)).val<(edgeId O p (.inl z.val,false)).val:=by
  let i:=addr (signal O p q.val.1);let k:=addr (signal O p z.val.1)
  have inc:i<k:=by
    by_contra! ge;have bad:=Ordinal.monotone (marks O p j) ge;exact (Nat.not_lt_of_ge bad) less
  have nb:0<b:=(Nat.zero_le _).trans_lt j.isLt
  have scaled:i*b+j.val<k*b+j.val:=Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right inc nb) _
  have on_:flag O p (i*b+j.val)=true:=by rw [flag,Ordinal.flat_cell];exact (atBlock O p j q).property
  have ordered:=Ordinal.strict_on (flag O p) scaled on_
  have a:=(spoke_ends O p q.val false).1;have c:=(spoke_ends O p z.val false).1
  rw [q.property] at a;rw [z.property] at c
  change _=CompactRank.count (flag O p) (i*b+j.val)*2+0 at a
  change _=CompactRank.count (flag O p) (k*b+j.val)*2+0 at c
  omega

end Paper7.CircuitBlocks.Boundary.BlockEntry
#print axioms Paper7.CircuitBlocks.Boundary.BlockEntry.physical_order

