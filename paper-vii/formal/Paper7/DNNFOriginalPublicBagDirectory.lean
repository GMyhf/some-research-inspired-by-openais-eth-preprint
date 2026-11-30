import Paper7.DNNFOriginalPublicBagPrice

/-! The list of all bag invocations is determined by the true erased tree
geometry. Its offsets agree with every original name field and its
ordered occurrences cover all bag leaves, even when their lengths vanish. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource
open OrdinarySource DefinitionalCNF BitStream WordSimulation WordSimulation.MultiTape OrdinaryFile.Writer

structure Entry where
  first : ℕ
  count : ℕ
  deriving DecidableEq

def entries (a pos : ℕ) : Shape V→List Entry
  | .bag b=>[⟨pos+3,b.length⟩]
  | .attach l r=>entries a (pos+2) l++entries a (pos+2+extent a l) r

def paths : Shape V→List (List Bool)
  | .bag _=>[[]]
  | .attach l r=>(paths l).map (false::·)++(paths r).map (true::·)

def lengthAt (s : Shape V) (p : List Bool):=((bagAt s p).getD []).length

theorem entries_eq (a pos : ℕ) (s : Shape V) :
    entries a pos s=(paths s).map (fun p=>⟨pos+start a s p,lengthAt s p⟩) := by
  induction s generalizing pos with
  | bag b=>rfl
  | attach l r lh rh=>
    simp only [entries,paths,lh,rh,List.map_append,List.map_map]
    congr 1
    · apply List.map_congr_left;intro p _;simp [start,lengthAt,bagAt,Nat.add_assoc]
    · apply List.map_congr_left;intro p _;simp [start,lengthAt,bagAt,Nat.add_assoc]

theorem members (s : Shape V) (p : List Bool) : p∈paths s ↔ ∃b,bagAt s p=some b:=by
  induction s generalizing p with
  | bag xs=>cases p <;> simp [bagAt,paths]
  | attach l r lh rh=>
    cases p with
    | nil=>simp [bagAt,paths]
    | cons d tail=>cases d <;> simp [bagAt,paths,lh,rh]

theorem erased_entries (a pos : ℕ) (s : Shape V) : entries a pos (erased s)=entries a pos s:=by
  induction s generalizing pos with
  | bag b=>simp [entries,erased,renameShape]
  | attach l r lh rh=>change entries a (pos+2) (erased l)++entries a (pos+2+extent a (erased l)) (erased r)=_;rw [lh,rh,extent_erased];rfl

def stepSize (a w : ℕ):=(w+1)*(a+1)+17+11*a
def next (slot a w : ℕ):=slot+stepSize a w

theorem ceiling_next (slot a w : ℕ) : BagScan.ceiling (BagScan.Hardware.arena slot a w) a=next slot a w:=by
  simp only [BagScan.ceiling,Cell.Hardware.work_address,BagScan.Hardware.arena,BagScan.location,next,stepSize]
  omega

theorem located_entries {m : ℕ} (s : Shape (Fin m)) (F : CNF (Fin m)) (e : Entry) (here : e∈entries (addressWidth m) 0 (erased s)) :
    ∃p b,bagAt s p=some b ∧ e=⟨start (addressWidth m) s p,b.length⟩ ∧
       let src:=(sourceCodec (address m)).bits (s,F)
       BagScan.location e.first (addressWidth m) b.length≤src.length ∧
        BagScan.raw (input src) e.first (addressWidth m) b.length=rawPins (Equiv.refl _) b.get := by
  rw [erased_entries,entries_eq] at here
  obtain ⟨p,hp,rfl⟩:=List.mem_map.mp here
  obtain ⟨b,hit⟩:=(members s p).mp hp
  have n : lengthAt s p=b.length:=by simp [lengthAt,hit]
  refine ⟨p,b,hit,by simp [n],?_⟩
  simpa only [Nat.zero_add] using original s F p b hit

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.located_entries
