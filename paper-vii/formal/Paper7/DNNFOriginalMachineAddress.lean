import Paper7.DNNFOriginalMachineSource

/-! Numeric source addresses target the exact little-endian digits in the
canonical input file. Every absent name resolves to the first blank cell.
Tree paths and clause positions suffice to compute every address. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape
open OrdinarySource OrdinaryFile.Writer BitStream WordSimulation DefinitionalCNF
open WordSimulation.MultiTape

theorem node_has (a : ℕ) (s : Shape V) (f : List Bool→ℕ→Fin a→P) (path : List Bool)
    (i : ℕ) (x : V) (h : nameAt s path i=some x) (j : Fin a) :
    Sum.inr (f path i j)∈nodes a s f := by
  induction s generalizing f path with
  | bag b=>
    cases path with
    | cons k path=>cases k <;> simp [nameAt] at h
    | nil=>
      have hi : i<b.length := by
        by_contra! bad
        simp [nameAt,List.getElem?_eq_none bad] at h
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      exact (series_has ..).mpr ⟨⟨i,hi⟩,List.mem_ofFn.mpr ⟨j,rfl⟩⟩
  | attach l r hl hr=>
    cases path with
    | nil=>simp [nameAt] at h
    | cons k rest=>
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      cases k with
      | false=>exact List.mem_append_left _ (hl (fun path=>f (false::path)) rest h)
      | true=>exact List.mem_append_right _ (hr (fun path=>f (true::path)) rest h)

theorem literal_has (a : ℕ) (F : CNF V) (r : Fin F.length) (i : Fin (F.get r).length) :
    (∀j : Fin a,Sum.inr (.literal r.val i.val j)∈formulaCells a F) ∧
      Sum.inr (.polarity r.val i.val)∈formulaCells a F := by
  constructor
  · intro j
    exact (series_has ..).mpr ⟨r,(series_has ..).mpr ⟨i,List.mem_append_left _ (List.mem_ofFn.mpr ⟨j,rfl⟩)⟩⟩
  · exact (series_has ..).mpr ⟨r,(series_has ..).mpr ⟨i,List.mem_append_right _ List.mem_cons_self⟩⟩

theorem pinned {m : ℕ} (s : Shape (Fin m)) (F : CNF (Fin m)) (p : SourcePin (addressWidth m))
    (live : sourcePins s F p=true) : Sum.inr p∈cells s F (addressWidth m) := by
  have valid (r i : ℕ) (hit : (F[r]?.bind (fun xs=>xs[i]?)).isSome) :
      ∃ row : Fin F.length,∃ col : Fin (F.get row).length,r=row.val ∧ i=col.val := by
    by_cases hr : r<F.length
    · rw [List.getElem?_eq_getElem hr] at hit
      have bound : i<F[r].length := by
        by_contra! bad
        simp [List.getElem?_eq_none bad] at hit
      exact ⟨⟨r,hr⟩,⟨i,bound⟩,rfl,rfl⟩
    · simp [List.getElem?_eq_none (by omega : F.length≤r)] at hit
  cases p with
  | bag path i j=>
    cases h : nameAt s path i with
    | none=>simp [sourcePins,h] at live
    | some x=>exact List.mem_append_left _ (node_has _ s SourcePin.bag path i x h j)
  | literal r i j=>
    cases h : F[r]?.bind (fun xs=>xs[i]?) with
    | none=>simp [sourcePins,h] at live
    | some x=>
      obtain ⟨a,b,rfl,rfl⟩:=valid r i (by simp [h])
      exact List.mem_append_right _ (List.mem_cons_of_mem _ ((literal_has _ F a b).1 j))
  | polarity r i=>
    cases h : F[r]?.bind (fun xs=>xs[i]?) with
    | none=>simp [sourcePins,h] at live
    | some x=>
      obtain ⟨a,b,rfl,rfl⟩:=valid r i (by simp [h])
      exact List.mem_append_right _ (List.mem_cons_of_mem _ (literal_has _ F a b).2)

def locate [DecidableEq P] (p : P) : List (Cell P)→ℕ
  | []=>0
  | x::xs=>if x=.inr p then 0 else locate p xs+1

theorem locate_le [DecidableEq P] (p : P) (xs : List (Cell P)) : locate p xs≤xs.length := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp only [locate,List.length_cons];split <;> omega

theorem locate_hit [DecidableEq P] (p : P) (xs : List (Cell P)) (h : Sum.inr p∈xs) :
    xs[locate p xs]?=some (.inr p) := by
  induction xs with
  | nil=>simp at h
  | cons x xs ih=>
    by_cases eq : x=.inr p
    · simp [locate,eq]
    · have tail : Sum.inr p∈xs:=(List.mem_cons.mp h).resolve_left (Ne.symm eq)
      simp [locate,eq,ih tail]

theorem locate_miss [DecidableEq P] (p : P) (xs : List (Cell P)) (h : Sum.inr p∉xs) :
    locate p xs=xs.length := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    have eq : x≠.inr p:=fun e=>h (List.mem_cons.mpr (Or.inl e.symm))
    simp [locate,eq,ih (fun hit=>h (List.mem_cons_of_mem _ hit))]

def port [DecidableEq P] (xs : List (Cell P)) (p : P) : Flat.Sig := ⟨locate p xs,false⟩

theorem port_fits [DecidableEq P] (xs : List (Cell P)) (p : P) : (port xs p).cell<xs.length+1 :=
  Nat.lt_succ_of_le (locate_le p xs)

def input (xs : Tape) : ℤ→Bool := Flat.external xs.get

theorem read_port [DecidableEq P] (xs : List (Cell P)) (v : P→Bool) (p : P)
    (present : v p=true→Sum.inr p∈xs) : Flat.sample (input (view v xs)) (port xs p)=v p := by
  let n:=locate p xs
  change xor (input (view v xs) (n:ℤ)) false=v p
  rw [Bool.xor_false]
  by_cases h : Sum.inr p∈xs
  · have did:=locate_hit p xs h
    change xs[n]?=_ at did
    have hn : n<xs.length:=by
      by_contra! bad
      simp [List.getElem?_eq_none bad] at did
    have hv : n<(view v xs).length:=by simpa [view] using hn
    have at_:=Flat.external_at (view v xs).get ⟨n,hv⟩
    change input (view v xs) n=(view v xs)[n] at at_
    rw [at_]
    simp only [view,List.getElem_map]
    rw [show xs[n]=Sum.inr p from by simpa only [List.getElem?_eq_getElem hn,Option.some.injEq] using did]
    rfl
  · have blank : v p=false:=Bool.eq_false_iff.mpr (fun on_=>h (present on_))
    have absent : n=xs.length:=locate_miss p xs h
    simp [absent,input,Flat.external,view,blank]

theorem original_port {m : ℕ} (s : Shape (Fin m)) (F : CNF (Fin m)) (p : SourcePin (addressWidth m)) :
    Flat.sample (input ((sourceCodec (address m)).bits (s,F))) (port (cells s F _) p)=sourcePins s F p := by
  rw [←actual_file]
  exact read_port (cells s F _) _ p (pinned s F p)

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.original_port
