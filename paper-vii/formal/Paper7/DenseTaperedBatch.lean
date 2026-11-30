import Paper7.DensePacketRunningTime

/-! Heterogeneous output lengths at different retained mesh nodes cost only
polynomial space, even with an exponential time budget for each callback.
A returned word cannot mark a cell beyond both its input and its head bound. -/
noncomputable section
namespace Paper7.DensePacketRing.Timed
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open MainUniform MainUniform.Numbers MainUniform.SumDispatch NativeDfsActive.Storage
open CircuitLanguages.Relativized CircuitLanguages.Relativized.Counter
open WordSimulation.MultiTape QuadraticVerifier.RankReduction.Physical.Walsh.Replay

private theorem unwritten (D : Decider) (x : Input) (o : Fin D.k) (k : Fin 2) (z t W : ℕ) (far : W<z)
    (h : Contained D.machine (D.initial x) t W) :
    (run D.machine (D.initial x) t).tape o (z:ℤ) k=(D.initial x).tape o (z:ℤ) k := by
  induction t with
  | zero=>rfl
  | succ t ih=>
    have lo := (h t (Nat.le_succ t) o).2
    have ne : (z:ℤ)≠(run D.machine (D.initial x) t).head o := by omega
    change (if (z:ℤ)=(run D.machine (D.initial x) t).head o then _ else _)=_
    rw [if_neg ne];exact ih (fun i h' j=>h i (h'.trans (Nat.le_succ _)) j)

theorem returned_space {D : Decider} {o : Fin D.k} {x y : Input} {t W : ℕ} (h : FileCall.Returns D o x y t W) :
    y.1 ≤ x.1+W+1 := by
  by_contra! big
  let z := x.1+W+1
  have mark := (at_cell y z big).2
  have old := unwritten D x o 1 z t W (by dsimp [z];omega) h.2.2.2
  rw [h.2.2.1,mark,source_cells] at old
  have blank : RawWriter.sourceCell x (z:ℤ) 1=false := by simp [RawWriter.sourceCell,show ¬z<x.1 by dsimp [z];omega]
  split at old <;> simp_all

variable {α : Type} {src out ans : α→Files.Word} {gas : α→ℕ}

theorem short_ (h : Timed src out gas) : Small (fun x=>(src x).length) (fun x=>(out x).length) := by
  obtain ⟨D,o,A,e,run_⟩:=h
  have poly : PolyBound (fun n=>n+A*(n+1)^e+1) := by
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨C,d,cap⟩:=poly
  refine ⟨C,d,?_⟩
  intro x;obtain ⟨t,_,ok⟩:=run_ x
  exact (returned_space ok).trans (cap _)

theorem congr_ (h : Timed src out gas) (eq_ : ∀x,out x=ans x) : Timed src ans gas := by
  obtain ⟨D,o,A,e,run_⟩:=h;exact ⟨D,o,A,e,fun x=>eq_ x ▸ run_ x⟩

theorem after (h : Timed src out gas) (op : Computes (fun x=>pair (out x) (src x)) ans) (pos : ∀x,0<gas x) :
    Timed src ans gas := h.post (NativeValueOracle.Capped.totalize op) h.short_ pos

theorem many (n : α→ℕ) (f : (x:α)→Fin (n x)→Files.Word) (cnt : N src n) (pos : ∀x,0<n x) (fuel : ∀x,0<gas x)
    (item : Timed (key src (n:=n)) (fun z=>f z.1 z.2) (gas ∘ Sigma.fst)) : Timed src (fun x=>(List.ofFn (f x)).flatten) gas := by
  let W := fun x=>pair (src x) (tally (n x))
  obtain ⟨A,e,ls⟩:=item.short_
  let b := fun x=>(A*((W x).length+1)^e)
  have small : Small (fun x=>(W x).length) b := ⟨A,e,fun _=>le_rfl⟩
  have each (x : α) (j : Fin (n x)) : (f x j).length≤b x := by
    have shorter : (key src (⟨x,j⟩ : Item n)).length≤(W x).length := by
      simp only [key,W,Product.pair_size,tally,List.length_replicate];omega
    exact (ls ⟨x,j⟩).trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.add_le_add_right shorter _) _))
  exact Timed.pre (NativeValueOracle.Capped.totalize ((copy src).computes.both cnt))
    (collect_le src n f b each small pos fuel item) fuel

end Paper7.DensePacketRing.Timed
#print axioms Paper7.DensePacketRing.Timed.returned_space
#print axioms Paper7.DensePacketRing.Timed.many
