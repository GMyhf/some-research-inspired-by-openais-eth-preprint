import Paper7.DNNFOriginalPublicPackedGenerate
import Paper7.WordMultiTapeDisjointScatter

/-! Copy a sorted pair back into a persistent bag slot and a carry word.
The bank and the carry both lie below the fixed cell workspace. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.Interpreter
open Cell Cell.Hardware

def offset : Port a→ℕ | .present=>0 | .bit j=>j.val+1
def spot (b : ℕ) (p : Port a):=b+offset p

theorem fit (p : Port a) : offset p<a+1:=by cases p with | present=>simp [offset] | bit j=>simp [offset]

theorem unique (p q : Port a) (e : offset p=offset q) : p=q:=by
  cases p <;> cases q <;> simp_all [offset,Fin.ext_iff]

def atPort (i : Fin (a+1)) : Port a:=Fin.cases .present (fun j=>.bit j) i
theorem offset_at (i : Fin (a+1)) : offset (atPort i)=i.val:=by refine Fin.cases rfl (fun _=>rfl) i

def target (slot carry : ℕ) : PairPort a→ℕ
  | .inl p=>spot slot p | .inr p=>spot carry p
def copies (slot carry t a : ℕ):=
  Packed.Writer.series (maxAddress t a) (maxAddress t a+(a+1)) slot carry 1 (a+1)

theorem packed_left (t : ℕ) (p : Port a) : Packed.address t (.inl p)=maxAddress t a+offset p:=by cases p <;> rfl
theorem packed_right (t : ℕ) (p : Port a) : Packed.address t (.inr p)=maxAddress t a+(a+1)+offset p:=by
  cases p <;> simp [Packed.address,Packed.index,offset]
  omega

theorem member (slot carry t : ℕ) (p : PairPort a) : (Packed.address t p,target slot carry p)∈copies slot carry t a:=by
  rcases p with p|p
  · apply List.mem_flatMap.mpr
    refine ⟨offset p,List.mem_range.mpr (fit p),?_⟩
    simp [Packed.Writer.pair,packed_left,target,spot]
  · apply List.mem_flatMap.mpr
    refine ⟨offset p,List.mem_range.mpr (fit p),?_⟩
    simp [Packed.Writer.pair,packed_right,target,spot]

theorem source (slot carry t a : ℕ) (r : Flat.Scatter.Move) (h : r∈copies slot carry t a) :
    ∃p : PairPort a,r=(Packed.address t p,target slot carry p) := by
  obtain ⟨i,hi,hit⟩:=List.mem_flatMap.mp h
  let p:=atPort (⟨i,List.mem_range.mp hi⟩:Fin (a+1))
  have pos : offset p=i:=offset_at _
  simp only [Packed.Writer.pair,List.mem_cons,List.not_mem_nil,or_false,Nat.mul_one] at hit
  rcases hit with rfl|rfl
  · exact ⟨.inl p,by simp [packed_left,target,spot,pos]⟩
  · exact ⟨.inr p,by simp [packed_right,target,spot,pos]⟩

theorem target_unique (slot carry : ℕ) (ends : slot+a+1≤carry) (p q : PairPort a) (eq : target slot carry p=target slot carry q) : p=q:=by
  rcases p with p|p <;> rcases q with q|q
  · exact congrArg Sum.inl (unique p q (Nat.add_left_cancel eq))
  · have e:=fit p;change slot+offset p=carry+offset q at eq;omega
  · have e:=fit q;change carry+offset p=slot+offset q at eq;omega
  · exact congrArg Sum.inr (unique p q (Nat.add_left_cancel eq))

theorem commit (m : ℤ→Bool) (slot carry t a : ℕ) (separate : slot+a+1≤carry) (cap : carry+a+1≤t) (p : PairPort a) :
    rows 0 m (Flat.Scatter.program (copies slot carry t a)) (target slot carry p)=m (Packed.address t p) := by
  have low (p : PairPort a) : target slot carry p<t:=by rcases p with v|v <;> have := fit v <;> simp [target,spot] <;> omega
  have high (p : PairPort a) : t≤Packed.address t p:=by simp [Packed.address,work_address];omega
  have safe (u : Flat.Scatter.Move) (hu : u∈copies slot carry t a) (v : Flat.Scatter.Move) (hv : v∈copies slot carry t a) : u.1≠v.2:=by
    obtain ⟨x,rfl⟩:=source _ _ _ _ u hu
    obtain ⟨y,rfl⟩:=source _ _ _ _ v hv
    exact (low y).trans_le (high x) |>.ne'
  have consistent (u : Flat.Scatter.Move) (hu : u∈copies slot carry t a) (v : Flat.Scatter.Move) (hv : v∈copies slot carry t a) (eq : u.2=v.2) : u.1=v.1:=by
    obtain ⟨x,rfl⟩:=source _ _ _ _ u hu
    obtain ⟨y,rfl⟩:=source _ _ _ _ v hv
    exact congrArg (Packed.address t) (target_unique _ _ separate x y eq)
  exact Flat.Scatter.separated m _ safe consistent _ (member slot carry t p)

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan.commit
