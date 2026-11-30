import Paper7.NativeDfsReindex

noncomputable section
namespace Paper7.NativeDfsNetwork
open NativeNetwork NativePackets NativeTiles ModeLabels NativePhysicalSlots
variable {R:Type} [CommRing R] {E V W a P d G:ℕ}
  (x:Fin E→Fin V) (y:Fin E→Fin W)
  (A:(v:Fin V)→({e:Fin E // x e=v}→Bool)→R)
  (Z:(w:Fin W)→({e:Fin E // y e=w}→Bool)→R)
  (loc:Locations a P E) (uniq:Function.Injective loc) (s:Symbols P G)
  (rg:Fin V→Fin G) (cg:Fin W→Fin G)
  (front:∀j,rowTag s d (loc j).1 (loc j).2=rg (x j)) (back:∀j,colTag s d (loc j).1 (loc j).2=cg (y j))

def edgeNumber (g:Fin G):ChildEdge (packing x y A Z loc uniq) (ownership x y A Z loc uniq s rg cg front back) g≃Fin (childE x y rg cg g):=
  (halves (packing x y A Z loc uniq) (ownership x y A Z loc uniq s rg cg front back) g).trans (halfNumber x y rg cg g)

omit [CommRing R] in
theorem old_at (g:Fin G) (j:ChildEdge (packing x y A Z loc uniq) (ownership x y A Z loc uniq s rg cg front back) g):
    oldNumber rg cg g (oldVertex (packing x y A Z loc uniq) (ownership x y A Z loc uniq s rg cg front back) g j)=leftID x y rg cg g (edgeNumber x y A Z loc uniq s rg cg front back g j):=by
  let h:={h:Fin E // rg (x h)=g} ⊕ {h:Fin E // cg (y h)=g}
  let i:h:=(halves (packing x y A Z loc uniq) (ownership x y A Z loc uniq s rg cg front back) g) j
  have drop: (halfNumber x y rg cg g).symm (halfNumber x y rg cg g i)=i:=(halfNumber x y rg cg g).symm_apply_apply i
  refine Eq.trans ?_ (congrArg (fun t:h=>oldNumber rg cg g (halfOwner x y rg cg g t)) drop.symm)
  cases j <;>rfl

omit [CommRing R] in
theorem new_at (g:Fin G) (j:ChildEdge (packing x y A Z loc uniq) (ownership x y A Z loc uniq s rg cg front back) g):
    packetVertex (packing x y A Z loc uniq) (ownership x y A Z loc uniq s rg cg front back) g j=rightID x y rg cg g loc (edgeNumber x y A Z loc uniq s rg cg front back g j):=by
  let h:={h:Fin E // rg (x h)=g} ⊕ {h:Fin E // cg (y h)=g}
  let i:h:=(halves (packing x y A Z loc uniq) (ownership x y A Z loc uniq s rg cg front back) g) j
  have drop: (halfNumber x y rg cg g).symm (halfNumber x y rg cg g i)=i:=(halfNumber x y rg cg g).symm_apply_apply i
  refine Eq.trans ?_ (congrArg (fun t:h=>(loc (halfEdge t)).1) drop.symm)
  cases j with
  | inl v=>
    exact (congrArg Prod.fst (lookup loc uniq v.1 (((ownership x y A Z loc uniq s rg cg front back)).tiles.rowAt v.1 ⟨g,v.2⟩))).symm
  | inr v=>
    exact (congrArg Prod.fst (lookup loc uniq v.1 (((ownership x y A Z loc uniq s rg cg front back)).tiles.colAt v.1 ⟨g,v.2.1,v.2.2⟩))).symm

variable (g:Fin G) (T:Fin P→Bits ((ownership x y A Z loc uniq s rg cg front back)).tiles g→R) (local_:PacketLocal (packing x y A Z loc uniq) (ownership x y A Z loc uniq s rg cg front back) g T)

def child:Net R:=reindex (attach (packing x y A Z loc uniq) (ownership x y A Z loc uniq s rg cg front back) g T local_) (edgeNumber x y A Z loc uniq s rg cg front back g) (oldNumber rg cg g) (Equiv.refl (Fin P))
omit [CommRing R] in
theorem child_endpoints (j:Fin (childE x y rg cg g)):
    (child x y A Z loc uniq s rg cg front back g T local_).left j=leftID x y rg cg g j ∧
    (child x y A Z loc uniq s rg cg front back g T local_).right j=rightID x y rg cg g loc j:=by
  obtain ⟨i,rfl⟩:=((edgeNumber x y A Z loc uniq s rg cg front back g)).surjective j
  change oldNumber rg cg g (oldVertex (packing x y A Z loc uniq) (ownership x y A Z loc uniq s rg cg front back) g (((edgeNumber x y A Z loc uniq s rg cg front back g)).symm ((edgeNumber x y A Z loc uniq s rg cg front back g) i)))=_ ∧ packetVertex (packing x y A Z loc uniq) (ownership x y A Z loc uniq s rg cg front back) g (((edgeNumber x y A Z loc uniq s rg cg front back g)).symm ((edgeNumber x y A Z loc uniq s rg cg front back g) i))=_
  rw [Equiv.symm_apply_apply]
  exact ⟨old_at ..,new_at ..⟩
theorem child_value:contraction (child x y A Z loc uniq s rg cg front back g T local_)=contraction (attach (packing x y A Z loc uniq) (ownership x y A Z loc uniq s rg cg front back) g T local_):=
  reindexed (attach (packing x y A Z loc uniq) (ownership x y A Z loc uniq s rg cg front back) g T local_) (edgeNumber x y A Z loc uniq s rg cg front back g) (oldNumber rg cg g) (Equiv.refl _)

end Paper7.NativeDfsNetwork
#print axioms Paper7.NativeDfsNetwork.child_endpoints
#print axioms Paper7.NativeDfsNetwork.child_value
