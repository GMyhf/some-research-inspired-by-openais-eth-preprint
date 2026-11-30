import Paper7.DenseMarginalGraphProducts
import Paper7.NativeDfsFrozenLayout

/-! One indexed ingestion pass materializes both working banks. Each
conversion sees its public file and one original word. The working
graph keeps exactly the same incidences and indexed table lengths. -/
noncomputable section
namespace Paper7.DenseMarginalFile
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers
open FinitePrecision (Word)
attribute [local irreducible] Computes Prints

def scalar (w : ℕ) (z : ℤ) := NativeBinary.encode w (z : Word w)

def Side.convert {e q p : ℕ} (S : Side e q p) (w : ℕ) (f : ℤ → ℤ) : Side e q w where
  vertices := S.vertices
  arity := S.arity
  port := S.port
  value v x := f (S.value v x)

def Bank.convert (b : Bank) (w : ℕ) (hw : 0 < w) (f : ℤ → ℤ) : Bank :=
  ⟨b.edges,b.colors,w,b.positive,hw,b.side.convert w f⟩

def Graph.convert (p : Graph) (w : ℕ) (hw : 0 < w) (f : ℤ → ℤ) : Graph :=
  ⟨p.edges,p.colors,w,p.positive,hw,p.left.convert w f,p.right.convert w f⟩

theorem bank_conversion {α : Type} {s : α → Files.Word} (p : α → Bank) (w : α → ℕ)
    (hw : ∀ x, 0 < w x) (f : α → ℤ → ℤ) (ctx : α → Files.Word)
    (old : Computes s (Bank.file ∘ p)) (width : N s w) (parameter : Computes s ctx)
    (conv : Computes (fun z : α × ℤ => pair (ctx z.1) (scalar (p z.1).width z.2))
        (fun z => scalar (w z.1) (f z.1 z.2))) :
    Computes s (fun x => ((p x).convert (w x) (hw x) (f x)).file) := by
  let n := fun x => (p x).side.vertices
  let vs := SumDispatch.key s (n := n)
  let b := fun z : SumDispatch.Item n => p z.1
  let local_ := fun z : SumDispatch.Item n => (b z).table z.2
  let cnt := Source.count ∘ local_
  let ij := SumDispatch.key vs (n := cnt)
  have orig := SumDispatch.source s n
  have table_ : Computes vs (Source.file ∘ local_) :=
    Bank.table_file b Sigma.snd (orig.then_ (old.reindex Sigma.fst)) (SumDispatch.ordinal s n)
  have rows := SumDispatch.source vs cnt
  let src := fun t : SumDispatch.Item cnt => local_ t.1
  let address := fun t : SumDispatch.Item cnt => (t.1.1, (src t).row t.2)
  have input_ := Source.read src Sigma.snd (rows.then_ (table_.reindex Sigma.fst)) (SumDispatch.ordinal vs cnt)
  have context := rows.then_ ((orig.then_ (parameter.reindex Sigma.fst)).reindex Sigma.fst)
  have entry := (context.both input_).then_ (conv.reindex address)
  let value := fun (z : SumDispatch.Item n) (j : Fin (cnt z)) => f z.1 ((local_ z).row j)
  have raw := Words.write vs (w ∘ Sigma.fst) cnt value (fun z => Nat.pow_pos (local_ z).colors)
    (table_.then_ (Source.measured.reindex local_)) entry
  have newWidth := orig.then_ (width.reindex Sigma.fst)
  have t := table_.first.both (table_.second.first.both (newWidth.both raw))
  let target := fun x => (p x).convert (w x) (hw x) (f x)
  have banks := Records.table s n (fun x v => ((target x).table v).file) old.first t
  exact old.first.both (old.second.first.both banks)

theorem graph_conversion {α : Type} {s : α → Files.Word} (p : α → Graph) (w : α → ℕ)
    (hw : ∀ x, 0 < w x) (f : α → ℤ → ℤ) (ctx : α → Files.Word)
    (old : Computes s (Graph.file ∘ p)) (width : N s w) (parameter : Computes s ctx)
    (conv : Computes (fun z : α × ℤ => pair (ctx z.1) (scalar (p z.1).width z.2))
        (fun z => scalar (w z.1) (f z.1 z.2))) :
    Computes s (fun x => ((p x).convert (w x) (hw x) (f x)).file) := by
  have L := bank_conversion (Graph.leftBank ∘ p) w hw f ctx old.second.second.second.first width parameter conv
  have R := bank_conversion (Graph.rightBank ∘ p) w hw f ctx old.second.second.second.second width parameter conv
  exact old.first.both (width.both (old.second.second.first.both (L.both R)))

def lifted (p : ℕ) (z : ℤ) : ℤ := (z : Word p).val

theorem zeros_file {α : Type} {s : α → Files.Word} {k : α → ℕ} (count : N s k) :
    Computes s (fun x => List.replicate (k x) false) :=
  (count.then_ (substitute _ (fun _ => [false])).computes).congr (fun x => Labels.fill_false (k x))

theorem extend_file {α : Type} (p w : α → ℕ) (le : ∀ x, p x ≤ w x) :
    Computes (fun z : α × ℤ => pair (tally (w z.1 - p z.1)) (scalar (p z.1) z.2))
        (fun z => scalar (w z.1) (lifted (p z.1) z.2)) := by
  let src := fun z : α × ℤ => pair (tally (w z.1 - p z.1)) (scalar (p z.1) z.2)
  have old := (copy src).computes
  apply (old.second.append (zeros_file old.first)).congr
  intro z
  simp only [scalar, lifted, Int.cast_natCast]
  exact (NativeDfsLeaf.FrozenInput.extension _ _ (le z.1) _).symm

end Paper7.DenseMarginalFile
#print axioms Paper7.DenseMarginalFile.graph_conversion
#print axioms Paper7.DenseMarginalFile.extend_file
