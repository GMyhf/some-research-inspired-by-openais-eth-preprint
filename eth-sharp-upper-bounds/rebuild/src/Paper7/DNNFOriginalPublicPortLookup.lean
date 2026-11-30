import Paper7.DNNFOriginalPublicSourceScan

/-! The order of the printed bag, literal, and polarity addresses agrees
with every original input port. An absent port selects the final blank
location, including for empty clauses, bags and address widths. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Geometry.Directory

def ports : ℕ→List (Cell P)→List (P×ℕ)
  | _,[]=>[]
  | p,.inl _::xs=>ports (p+1) xs
  | p,.inr x::xs=>(x,p)::ports (p+1) xs

def findPort [DecidableEq P] (x : P) (blank : ℕ) : List (P×ℕ)→ℕ
  | []=>blank
  | (y,n)::xs=>if y=x then n else findPort x blank xs

theorem found [DecidableEq P] (p : ℕ) (xs : List (Cell P)) (x : P) :
    findPort x (p+xs.length) (ports p xs)=p+locate x xs := by
  induction xs generalizing p with
  | nil=>rfl
  | cons y xs ih=>
    have h : p+(y::xs).length=(p+1)+xs.length:=by simp;omega
    cases y with
    | inl b=>
      simp only [ports,locate,Sum.inl_ne_inr,if_false,h,ih];omega
    | inr z=>
      by_cases e : z=x
      · simp [locate,ports,findPort,e]
      · simp only [ports,findPort,e,if_false,locate,Sum.inr.injEq,h,ih];omega

def kind (p : SourcePin a) := tag (.inr p)

theorem port_entries (xs : List (Cell (SourcePin a))) (p : ℕ) :
    entries p (xs.map tag)=(ports p xs).map (Prod.map kind id) := by
  induction xs generalizing p with
  | nil=>rfl
  | cons h xs ih=>
    cases h with
    | inl b=>simpa [entries,ports,tag,field] using ih (p+1)
    | inr x=>
      cases x <;> simp [entries,ports,kind,field,tag,ih]

theorem tags_live (xs : List (Cell (SourcePin a))) : Tag.stop∉xs.map tag := by
  intro h
  obtain ⟨x,_,eq⟩:=List.mem_map.mp h
  cases x with | inl b=>cases eq | inr p=>cases p <;> cases eq

theorem original {V : Type} (s : OrdinarySource.Shape V) (F : DefinitionalCNF.CNF V) (a : ℕ) :
    let bs:=cells s F a
    let ls:=(grammar (erased s) (F.map List.length)).flatMap (expand a)
    entries 0 ls=(ports 0 bs).map (Prod.map kind id) ∧
      ∀p : SourcePin a,findPort p bs.length (ports 0 bs)=(port bs p).cell := by
  dsimp only
  rw [actual,port_entries]
  exact ⟨rfl,fun p=>by simpa [port] using found 0 (cells s F a) p⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Geometry.Directory
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Geometry.Directory.original
