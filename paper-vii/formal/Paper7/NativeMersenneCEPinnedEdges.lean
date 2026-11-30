import Paper7.NativeMersenneCECrossings
import Paper7.NativeMersenneOriginalChoice

/-! The matching's actual edge list is pinned only after assigning the
chronological labels and placing the original edges. Each edge's two
pin values are read back at those very slots in the old unary tensors. -/
noncomputable section
namespace Paper7.NativeMersenne.GraphFirst
open NativePhysicalSlots NativePackets NativeTiles SelectedRows ModeLabels
open scoped BigOperators

def positions (s:ℕ):Fin (Scale.edges s)≃Fin (totalPackets s)×Fin (2^(Scale.a s)):=
  Equiv.ofBijective (NativePhysicalSlots.Packing.placement (chosenTag s)) (every_slot s)

def rowAt (a k:ℕ) (S:Symbols B 64) (p:Fin B) (v:Fin (2^a)):Bool:=
  let g:=rowTag S 0 p v
  (physicalPins a k S p g).1 ((rowSlots a S p g).symm ⟨v,rfl⟩)
def colAt (a k:ℕ) (S:Symbols B 64) (p:Fin B) (v:Fin (2^a)):Bool:=
  let g:=colTag S 0 p v;let r:=residue 0 v
  (physicalPins a k S p g).2 ⟨r,(colSlots a S p g r).symm ⟨v,rfl,rfl⟩⟩

theorem row_at (a k:ℕ) (S:Symbols B 64) (p:Fin B) (g:Fin 64) (v:Fin (2^a)) (h:rowTag S 0 p v=g):
    rowAt a k S p v=(physicalPins a k S p g).1 ((rowSlots a S p g).symm ⟨v,h⟩):=by subst g;rfl

theorem col_at (a k:ℕ) (S:Symbols B 64) (p:Fin B) (g:Fin 64) (r:Tile 0) (v:Fin (2^a))
    (h:colTag S 0 p v=g) (u:residue 0 v=r):
    colAt a k S p v=(physicalPins a k S p g).2 ⟨r,(colSlots a S p g r).symm ⟨v,h,u⟩⟩:=by subst g;subst r;rfl

def rowSpin (s:ℕ) (e:Fin (Scale.edges s)):Bool:=
  rowAt (Scale.a s) (Scale.k s) (GraphFirst.symbols s) ((positions s e).1) ((positions s e).2)
def colSpin (s:ℕ) (e:Fin (Scale.edges s)):Bool:=
  colAt (Scale.a s) (Scale.k s) (GraphFirst.symbols s) ((positions s e).1) ((positions s e).2)

def rows (R:Type) [CommRing R] (s:ℕ) (Y:Fin (Scale.edges s)→Bool) (g:Fin 64)
    (b:RowBits ((fullSheet (Scale.a s) (totalPackets s)).tile (GraphFirst.symbols s) 0) g):R:=
  ∏p,∏i,pin R (b p i) (Y ((positions s).symm (p,(rowSlots _ _ p g i).val)))
def cols (R:Type) [CommRing R] (s:ℕ) (X:Fin (Scale.edges s)→Bool) (g:Fin 64)
    (b:ColBits ((fullSheet (Scale.a s) (totalPackets s)).tile (GraphFirst.symbols s) 0) g):R:=
  ∏p,∏r,∏i,pin R (b p r i) (X ((positions s).symm (p,(colSlots _ _ p g r i).val)))

theorem real_rows (R:Type) [CommRing R] (s:ℕ):
    rows R s (rowSpin s)=unaryRows R (Scale.a s) (Scale.k s) (GraphFirst.symbols s):=by
  funext g b;unfold rows unaryRows;apply Finset.prod_congr rfl;intro p _;apply Finset.prod_congr rfl;intro i _
  apply congrArg (pin R _)
  simp only [rowSpin,Equiv.apply_symm_apply]
  let v:=rowSlots (Scale.a s) (GraphFirst.symbols s) p g i
  have one:=row_at (Scale.a s) (Scale.k s) (GraphFirst.symbols s) p g v.val v.property
  apply one.trans;rw [show (⟨v.val,v.property⟩:_)=v from rfl,Equiv.symm_apply_apply]

theorem real_cols (R:Type) [CommRing R] (s:ℕ):
    cols R s (colSpin s)=unaryCols R (Scale.a s) (Scale.k s) (GraphFirst.symbols s):=by
  funext g b;unfold cols unaryCols;apply Finset.prod_congr rfl;intro p _;apply Finset.prod_congr rfl;intro r _
  apply Finset.prod_congr rfl;intro i _;apply congrArg (pin R _)
  simp only [colSpin,Equiv.apply_symm_apply]
  let v:=colSlots (Scale.a s) (GraphFirst.symbols s) p g r i
  have one:=col_at (Scale.a s) (Scale.k s) (GraphFirst.symbols s) p g r v.val v.property.1 v.property.2
  apply one.trans;rw [show (⟨v.val,v.property.1,v.property.2⟩:_)=v from rfl,Equiv.symm_apply_apply]

end Paper7.NativeMersenne.GraphFirst
#print axioms Paper7.NativeMersenne.GraphFirst.real_rows
#print axioms Paper7.NativeMersenne.GraphFirst.real_cols
