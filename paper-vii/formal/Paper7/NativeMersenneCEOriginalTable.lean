import Paper7.NativeMersenneCEPinnedEdges
import Paper7.NativeMersenneCompleteBudget

/-! At the original degree-one matching and its literal CE placement,
the distinct admitted addresses, their 64-fold products, their exact
rational orders, and the sum over the same addresses. -/
noncomputable section
namespace Paper7.NativeMersenne.GraphFirst
open NativePhysicalSlots NativePackets NativeTiles FinitePrecision NativeCauchy ModeLabels SelectedRows SelectedPacket NativePacketSum SelectedRecurrence
open scoped BigOperators

abbrev Table (s:ℕ):=Picked (GraphFirst.symbols s)→AddressOf (Fin (2*Scale.k s)) (Scale.k s)
def pickedNumber (s:ℕ):Fin (Scale.chosen s)≃Picked (GraphFirst.symbols s):=
  Fintype.equivOfCardEq ((Fintype.card_fin _).trans (crossing_count s).symm)
def orderIndex (s:ℕ):Table s≃(Fin (Scale.chosen s)→AddressOf (Fin (2*Scale.k s)) (Scale.k s)):=
  (pickedNumber s).symm.arrowCongr (Equiv.refl _)

def sourceValue (R:Type) [CommRing R] (s p:ℕ) (β:Table s):R:=
  let S:=GraphFirst.symbols s;let L:=(fullSheet (Scale.a s) (totalPackets s)).tile S 0
  ∏g,value L S (Scale.pos_a s) (rootPoint (Scale.a s)) (1:R)
    (inherited L (rows R s (rowSpin s)) (cols R s (colSpin s)))
    (chosenAddress S (Scale.printed_width s p).1 β) g

theorem packet_formula (R:Type) [CommRing R] (s p:ℕ) (β:Table s):
    sourceValue R s p β=tableValue R (Scale.j s) (origin (Scale.a s)) (rootPoint (Scale.a s))
      (evenBank (Scale.chosen s) (Scale.j s) (Scale.a s)) (oddBank (Scale.chosen s) (Scale.a s)) (orderIndex s β):=by
  dsimp only [sourceValue];rw [real_rows,real_cols,original_pins,matched_values _ _ _ (Scale.side_two s) (Scale.side_room s)]
  exact (Equiv.prod_comp (pickedNumber s) (fun b:Picked (GraphFirst.symbols s)=>packet R (origin (Scale.a s)) (rootPoint (Scale.a s))
    (fun i:Fin (Scale.k s)=>rowAnchor (Scale.a s) i.val) Fin.val (labelFor (β b)) (fun i:Fin (2^(Scale.a s)/2)=>otherColumn (Scale.a s) i.val))).symm

theorem admitted (s p:ℕ) (β:Table s):
    sourceValue (Word (Scale.width s p)) s p β≠0 ∧
    SelectedRecurrence.weight (GraphFirst.symbols s) (chosenAddress (GraphFirst.symbols s) (Scale.printed_width s p).1 β)<Scale.width s p ∧
    totalDegreeOf (actualChoice (Scale.a s) (Scale.pos_a s) (Scale.side_room s) (GraphFirst.symbols s) (Scale.printed_width s p).1 β)≤
      wires (fullSheet (Scale.a s) (totalPackets s)).layout:=by
  have h:sourceValue (Word (Scale.width s p)) s p β≠0:=by rw [packet_formula];exact (Scale.same_scale s p).1 _
  refine ⟨h,?_,choice_limit ..⟩
  by_contra! bad
  let n:=Scale.width s p-1;let S:=GraphFirst.symbols s;let sh:=fullSheet (Scale.a s) (totalPackets s);let L:=sh.tile S 0
  have eq_:n+1=Scale.width s p:=by have z:0<Scale.width s p:=(Scale.printed_width s p).2;dsimp only [n];omega
  have two:(2:Word (Scale.width s p))^(n+1)=0:=by rw [eq_];simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^Scale.width s p)
  exact h (overflow L S (Scale.pos_a s) (rootPoint (Scale.a s)) (1:Word (Scale.width s p))
    (sh.printed ..) (actual_chart _ (Scale.pos_a s)).2 two _ _ (eq_.symm ▸ bad))

theorem table (s p:ℕ):
    Function.Injective (actualChoice (Scale.a s) (Scale.pos_a s) (Scale.side_room s) (GraphFirst.symbols s) (Scale.printed_width s p).1) ∧
    (∀β:Table s,sourceValue (Word (Scale.width s p)) s p β≠0) ∧
    Fintype.card (Table s)=((3*Scale.k s-1).choose (Scale.k s))^(Scale.chosen s) ∧
    2^(Scale.edges s/(132*Scale.sq s))≤Fintype.card (Table s) ∧ Fintype.card (Table s)≤2^(Scale.edges s/Scale.sq s) ∧
    (∑β:Table s,sourceValue (Word (Scale.width s p)) s p β)=
      NativeMersenne.total (Word (Scale.width s p)) (Scale.j s) (origin (Scale.a s)) (rootPoint (Scale.a s))
        (evenBank (Scale.chosen s) (Scale.j s) (Scale.a s)) (oddBank (Scale.chosen s) (Scale.a s)) ∧
    (∑β:Table s,sourceValue (Word (Scale.width s p)) s p β)≠0:=by
  have h:=Scale.same_scale s p
  have c:=Fintype.card_congr (orderIndex s)
  have sum_:(∑β:Table s,sourceValue (Word (Scale.width s p)) s p β)=
      ∑i,tableValue (Word (Scale.width s p)) (Scale.j s) (origin (Scale.a s)) (rootPoint (Scale.a s))
        (evenBank (Scale.chosen s) (Scale.j s) (Scale.a s)) (oddBank (Scale.chosen s) (Scale.a s)) i:=by
    simp only [packet_formula];exact Equiv.sum_comp (orderIndex s) _
  have positive:0<Scale.k s:=by have q:Scale.a s+2≤Scale.k s:=(Scale.scaled s).2.1;omega
  rw [c,sum_]
  exact ⟨unique_choice ..,fun β=>(admitted s p β).1,(table_count _ _ positive).1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩

def packetOrder (s:ℕ) (v:AddressOf (Fin (2*Scale.k s)) (Scale.k s)):ℤ:=
  (Scale.k s:ℤ)*(Scale.a s+1)+(∑i,(labelFor v i).val:ℕ)+(order (Scale.k s):ℤ)-∑b,(order (countOf (labelFor v) b):ℤ)

theorem exact_order (s p:ℕ) (β:Table s):sourceValue ℚ s p β≠0 ∧
    padicValRat 2 (sourceValue ℚ s p β)=∑b:Picked (GraphFirst.symbols s),packetOrder s (β b):=by
  let a:=Scale.a s;let k:=Scale.k s;let S:=GraphFirst.symbols s
  let val_ (b:Picked S):ℚ:=packet ℚ (origin a) (rootPoint a) (fun i:Fin k=>rowAnchor a i.val) Fin.val (labelFor (β b)) (fun i:Fin (2^a/2)=>otherColumn a i.val)
  have E:sourceValue ℚ s p β=∏b:Picked S,val_ b:=by
    dsimp only [sourceValue];rw [real_rows,real_cols,original_pins,matched_values _ _ _ (Scale.side_two s) (Scale.side_room s)]
  have odd_ (i:Fin k):Odd (gap (rootPoint a) (rowAnchor a i.val)):=by
    refine ⟨i.val,even_row a i.val (Scale.pos_a s) ?_⟩
    have hk:2*k≤2^a:=(Scale.scaled s).2.2.2
    have hi:=i.isLt;omega
  have mv (b:Picked S):val_ b≠0 ∧ padicValRat 2 (val_ b)=packetOrder s (β b):=
    packet_order (Scale.j s) _ _ _ _ (labelFor (β b)) _ odd_
  rw [E];constructor
  · exact Finset.prod_ne_zero_iff.mpr (fun b _=>(mv b).1)
  · exact (product_order _ _ (fun b _=>(mv b).1)).trans (Finset.sum_congr rfl (fun b _=>(mv b).2))

end Paper7.NativeMersenne.GraphFirst
#print axioms Paper7.NativeMersenne.GraphFirst.table
#print axioms Paper7.NativeMersenne.GraphFirst.exact_order
