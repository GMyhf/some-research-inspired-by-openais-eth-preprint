import Paper7.CircuitBlocksBoundarySuccessor

namespace Paper7.CircuitBlocks.Boundary.Source
open SharedCircuit TruthCNF CircuitLanguages.Relativized

noncomputable def pinSpot (O : Owners w g b) (p : Program (Gate (Fin w)) g):
    (chain O p).Pin≃{i:Fin ((w+g)*b) // flag O p i.val=true}:=
  (Equiv.ofBijective (asPair O p) (pairs_bijective O p)).trans (legalCells O p)
theorem spot_value (O : Owners w g b) (p : Program (Gate (Fin w)) g) (q : (chain O p).Pin):
    (pinSpot O p q).val.val=addr (signal O p q.1)*b+((chain O p).block q).val:=pair_value .. 

def linkFlag (O : Owners w g b) (p : Program (Gate (Fin w)) g):=Ordinal.flat b (linked O p)
theorem link_at (O : Owners w g b) (p : Program (Gate (Fin w)) g) (i : ℕ):
    linkFlag O p i= (flag O p i && later b (pinned O p) (i/b) (i%b)):=rfl
theorem link_spot (O : Owners w g b) (p : Program (Gate (Fin w)) g) (q : (chain O p).Pin):
    linkFlag O p (pinSpot O p q).val.val=true↔q.2.val<extra O p q.1:=by
  rw [spot_value,linkFlag,Ordinal.flat_cell,linked,Bool.and_eq_true]
  have on_:=((port_correct O p q.1 ((chain O p).block q)).mpr (order O p q.1 q.2).property)
  rw [on_,continues];exact and_iff_right rfl

noncomputable def linkSpot (O : Owners w g b) (p : Program (Gate (Fin w)) g) (e : (chain O p).Link):
    {i:Fin ((w+g)*b) // linkFlag O p i.val=true}:=
  let q:=(chain O p).older e
  ⟨(pinSpot O p q).val,(link_spot O p q).mpr e.2.isLt⟩

theorem link_bijective (O : Owners w g b) (p : Program (Gate (Fin w)) g):Function.Bijective (linkSpot O p):=by
  constructor
  · rintro ⟨s,i⟩ ⟨t,j⟩ eq
    have same:(chain O p).older ⟨s,i⟩=(chain O p).older ⟨t,j⟩:=
      (pinSpot O p).injective (Subtype.ext (congrArg (fun z:{j:Fin ((w+g)*b) // linkFlag O p j.val=true}=>z.val) eq))
    obtain rfl:=congrArg Sigma.fst same
    apply congrArg (fun a:Fin (extra O p s)=>(⟨s,a⟩:(chain O p).Link));apply Fin.ext
    exact congrArg (fun u:(chain O p).Pin=>u.2.val) same
  · rintro ⟨i,h⟩
    have on_:flag O p i.val=true:=by rw [link_at,Bool.and_eq_true] at h;exact h.1
    let v:{j:Fin ((w+g)*b) // flag O p j.val=true}:=⟨i,on_⟩
    let q:=(pinSpot O p).symm v
    have eq:(pinSpot O p q).val=i:=congrArg Subtype.val ((pinSpot O p).apply_symm_apply v)
    have nz:q.2.val<extra O p q.1:=(link_spot O p q).mp (by rw [eq];exact h)
    let e:(chain O p).Link:=⟨q.1,⟨q.2.val,nz⟩⟩
    have old:(chain O p).older e=q:=rfl
    refine ⟨e,Subtype.ext ?_⟩
    change (pinSpot O p ((chain O p).older e)).val=i;rw [old,eq]

def linkCount (O : Owners w g b) (p : Program (Gate (Fin w)) g):=CompactRank.count (linkFlag O p) ((w+g)*b)
noncomputable def linksOrder (O : Owners w g b) (p : Program (Gate (Fin w)) g):(chain O p).Link≃Fin (linkCount O p):=
  (Equiv.ofBijective (linkSpot O p) (link_bijective O p)).trans (Ordinal.numbering _ _)
theorem link_number (O : Owners w g b) (p : Program (Gate (Fin w)) g) (e : (chain O p).Link):
    (linksOrder O p e).val=CompactRank.count (linkFlag O p) (addr (signal O p e.1)*b+((chain O p).block ((chain O p).older e)).val):=by
  change CompactRank.count (linkFlag O p) (pinSpot O p ((chain O p).older e)).val.val=_
  rw [spot_value];rfl

end Paper7.CircuitBlocks.Boundary.Source
#print axioms Paper7.CircuitBlocks.Boundary.Source.link_number

