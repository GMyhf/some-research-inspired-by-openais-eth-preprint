import Paper7.DNNFOriginalPublicPrefixMachine
import Paper7.DNNFOriginalPublicPostorderHalt
import Paper7.WordMultiTapeResumePlaced

/-! The last tape of the source scanner is the first tape of the tree
parser. Its occupancy marker remains on a high track. The other two
parser tapes are genuinely unused throughout the preceding scans. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.PrefixFile
open OrdinarySource BitStream WordSimulation WordSimulation.MultiTape
open SourceTape SourceTape.BagSource

def front : Placement.Layout 9 11:=.prefix (by decide)
def rear : Placement.Layout 3 11 where
  slot:=![8,9,10]
  lookup i:=if i=8 then some 0 else if i=9 then some 1 else if i=10 then some 2 else none
  lookup_slot:=by intro i;fin_cases i <;> rfl
  slot_lookup:=by intro j i h;fin_cases j <;> fin_cases i <;> simp_all

def low : Placement.Layout 2 8:=.prefix (by decide)
def whole : Placement.Layout 8 8:=.refl 8
def background (q : ℕ) : Config q 11 8:=⟨fun _=>false,fun _=>0,fun _ _ _=>false⟩
def wide (C : Config q 9 8):=Placement.fill front whole (background q) C

theorem symbol (ys : List Bool) (z : ℤ) :
    Streaming.sym none (ys.map some) z=if z<0 then none else ys[z.toNat]? :=by
  unfold Streaming.sym
  split
  · rfl
  · simp only [List.getElem?_map]
    cases ys[z.toNat]? <;> rfl

theorem low_word (ys : List Bool) (z : ℤ) (i : Fin 2) :
    glyph (Streaming.sym none (ys.map some) z) (low.slot i)=PublicTree.digit (bitsAt ys z) i:=by
  rw [symbol]
  fin_cases i
  · change (if z<0 then none else ys[z.toNat]?).getD false = (if z<0 then false else ys[z.toNat]?.getD false)
    split <;> rfl
  · rfl

theorem projected (C : Config q 9 8) (ys : List Bool) (head : C.head pos=0)
    (tape : ∀z,C.tape pos z=glyph (Streaming.sym none (ys.map some) z)) :
    Placement.restrict rear low (Sequential.transfer (marks .scan) (wide C))=logical (bitsAt ys) ⟨.scan,0,[],[]⟩:=by
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext i
    fin_cases i
    · exact head
    · rfl
    · rfl
  · funext i z h
    fin_cases i
    · change C.tape pos z (low.slot h)=PublicTree.digit (bitsAt ys z) h
      rw [tape,low_word]
    · fin_cases h <;> rfl
    · change false=PublicTree.digit (bitsAt [] z) h
      have e : bitsAt [] z=false:=by simp [bitsAt]
      rw [e];fin_cases h <;> rfl

theorem ready_ports (xs : List Raw.Input) (a w : ℕ) (ys : List Bool) :
    (rewound xs a w ys).head pos=0 ∧ ∀z,(rewound xs a w ys).tape pos z=glyph (Streaming.sym none (ys.map some) z):=by
  refine ⟨?_,(image_bits xs a w ys).2⟩
  simp [rewound,RewindWindow.frame]

theorem placed_stop (p : Placement.Layout k K) (b : Placement.Layout B A) (M : Machine q k B)
    (base : Config q K A) (C : Config q k B) (end_ : M.table.get (code (read C))=none) :
    (Placement.machine p b M).table.get (code (read (Placement.fill p b base C)))=none:=by
  change (Placement.machine p b M).table[code (read (Placement.fill p b base C))]=none
  rw [Placement.fetched,Placement.restrict_fill]
  change (M.table.get (code (read C))).map _=none
  rw [end_];rfl

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.PrefixFile
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.PrefixFile.projected
