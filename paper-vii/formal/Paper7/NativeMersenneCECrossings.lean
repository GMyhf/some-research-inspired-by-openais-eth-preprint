import Paper7.NativeMersenneCEEqualLoads
import Paper7.NativeMersennePhysicalSlots

/-! For the actual packets, the two zero-coordinate symbols are
uniformly distributed over the 64-by-64 ordered pairs. The resulting
full physical sheet contains exactly the required number of crossings. -/
noncomputable section
namespace Paper7.NativeMersenne.GraphFirst
open NativeGraphLabels NativePhysicalSlots.Packing SourceSeats ModeLabels
open scoped BigOperators

def coordinate (s:ℕ):Fin (Scale.a s):=⟨0,by unfold Scale.a Scale.u Scale.sq;positivity⟩
abbrev totalPackets (s:ℕ):=packets (chosenTag s)
def symbols (s:ℕ):Symbols (totalPackets s) 64:=NativePhysicalSlots.symbols (labels (chosenTag s)) (coordinate s)

def namedPacket (tag:Fin E→Class a):Fin (packets tag)≃Class a×Fin (copies tag) where
  toFun:=unname tag
  invFun:=fun z=>name tag z.1 z.2
  left_inv p:=by
    let y:=finProdFinEquiv.symm p
    change finProdFinEquiv ((number a) ((number a).symm y.1),y.2)=p
    rw [Equiv.apply_symm_apply];exact finProdFinEquiv.apply_symm_apply p
  right_inv z:=named .. 

abbrev TailAt (d:Fin a) (h:ℕ):=(Rest d 64×Rest d 64)×Fin h

def headsAt (d:Fin a) (h:ℕ):Class a×Fin h≃Scale.PairHead×TailAt d h:=
  let e:=Equiv.funSplitAt d (Fin 64)
  {toFun:=fun z=>(((e z.1.2).1,(e z.1.1).1),(((e z.1.1).2,(e z.1.2).2),z.2)),
   invFun:=fun z=>((e.symm (z.1.2,z.2.1.1),e.symm (z.1.1,z.2.1.2)),z.2.2),
   left_inv:=fun z=>Prod.ext (Prod.ext (e.symm_apply_apply z.1.1) (e.symm_apply_apply z.1.2)) rfl,
   right_inv:=fun z=>by dsimp only;simp only [Equiv.apply_symm_apply]}

def heads (s:ℕ):Fin (totalPackets s)≃Scale.PairHead×TailAt (coordinate s) (copies (chosenTag s)):=
  (namedPacket (chosenTag s)).trans (headsAt (coordinate s) _)

theorem symbol_pair (s:ℕ) (p:Fin (totalPackets s)):
    ((heads s p).1.1,(heads s p).1.2)=(symbols s p false,symbols s p true):=rfl

def crosses (s:ℕ):Picked (symbols s)≃{h:Scale.PairHead//h.1≠h.2}×TailAt (coordinate s) (copies (chosenTag s)) where
  toFun p:=(⟨(heads s p.val).1,p.property⟩,(heads s p.val).2)
  invFun z:=⟨(heads s).symm (z.1.val,z.2),by
    change ((heads s ((heads s).symm _)).1.1≠(heads s ((heads s).symm _)).1.2)
    rw [Equiv.apply_symm_apply];exact z.1.property⟩
  left_inv p:=Subtype.ext ((heads s).symm_apply_apply p.val)
  right_inv z:=by simp only [Equiv.apply_symm_apply]

theorem crossing_count (s:ℕ):Fintype.card (Picked (symbols s))=Scale.chosen s:=by
  let U:=Fintype.card (TailAt (coordinate s) (copies (chosenTag s)))
  have N:totalPackets s=(64*64)*U:=by
    have e:=(Fintype.card_fin _).symm.trans (Fintype.card_congr (heads s))
    exact e.trans (by rw [Fintype.card_prod];change Fintype.card (Fin 64×Fin 64)*U=_;rw [Fintype.card_prod,Fintype.card_fin])
  have crossed_:Fintype.card (Picked (symbols s))=(64*63)*U:=
    (Fintype.card_congr (crosses s)).trans (by rw [Fintype.card_prod,Scale.head_count])
  have equal:Scale.allPackets s=64*Scale.blocks s:=
    Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos (Scale.a s)) ((Scale.counts s).2.trans (Scale.balanced_size s).2)
  have e:totalPackets s=64*Scale.blocks s:=(packet_total s).trans equal
  rw [crossed_];unfold Scale.chosen;omega

theorem actual_sheet (s:ℕ):NativePhysicalSlots.fromEdges (placement (chosenTag s))=fullSheet (Scale.a s) (totalPackets s):=by
  let loc:=placement (chosenTag s)
  have present:NativePhysicalSlots.occurs loc=fun _ _=>true:=by
    funext p i;exact (NativePhysicalSlots.occurs_iff ..).mpr ((every_slot s).2 (p,i))
  exact congrArg NativePhysicalSlots.Sheet.mk present

end Paper7.NativeMersenne.GraphFirst
#print axioms Paper7.NativeMersenne.GraphFirst.crossing_count
#print axioms Paper7.NativeMersenne.GraphFirst.actual_sheet
