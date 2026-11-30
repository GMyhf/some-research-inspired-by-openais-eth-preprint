import Paper7.MainUniformSparseClauseBits

/-! Normalization, negated literal units and cardinality tests are read
from the original clause-code table. Duplicate digit encodings are
counted at their first index only. -/
noncomputable section
namespace Paper7.MainUniform.SparseBits
open MainSparse SparseCodes SparseLogic NativeDfsControl NativeDfsControl.Files Numbers SumDispatch
open scoped BigOperators
variable {α β:Type} {s:α→Word} {t:β→Word} {n:α→ℕ} {k:ℕ}
def form (k:ℕ) {n:ℕ} (F:Form (Fin n)):Word:=List.ofFn (fun j:Code n k=>truth (clause j∈F))
abbrev Matrix (s:α→Word) (n:α→ℕ) (k:ℕ) (F:(x:α)→Form (Fin (n x))):Prop:=
  Test (key s (n:=fun x=>capacity (n x) k)) (fun z=>clause z.2∈F z.1)
theorem column (k:ℕ) (nv:N s n):Reader (key s (n:=fun x=>capacity (n x) k)) (fun z=>n z.1) (fun z=>clause z.2):=
  coded (k:=k) (n:=fun z:Item (fun x=>capacity (n x) k)=>n z.1) (earlierN nv) Sigma.snd (ordinal s _)
theorem leaders (k:ℕ) (nv:N s n):Test (key s (n:=fun x=>capacity (n x) k)) (fun z=>first z.2):=
  first_ (k:=k) (n:=fun z:Item (fun x=>capacity (n x) k)=>n z.1) (earlierN nv) Sigma.snd (ordinal s _)
theorem fromTape {F:(x:α)→Form (Fin (n x))} (raw:Computes s (fun x=>form k (F x))):Matrix s n k F:=by
  let Q:=fun x=>capacity (n x) k
  exact FilterRank.bit_ (key s (n:=Q)) (Q∘Sigma.fst) (fun z i=>truth (clause i∈F z.1)) Sigma.snd
    ((source s Q).then_ (raw.reindex Sigma.fst)) (ordinal s Q)
theorem toTape {F:(x:α)→Form (Fin (n x))} (nv:N s n) (db:Matrix s n k F):Computes s (fun x=>form k (F x)):=
  ClausePrefix.Raw.bitsFrom _ _ (rank_ k nv) db
theorem lookup {F:(x:α)→Form (Fin (n x))} (db:Matrix s n k F) (f:β→α) (old:Computes t (s∘f))
    (i:(x:β)→Code (n (f x)) k) (ix:N t (fun x=>(i x).val)):Test t (fun x=>clause (i x)∈F (f x)):=
  (old.both ix).then_ (db.reindex (fun x=>(⟨f x,i x⟩:Item (fun x=>capacity (n x) k))))
theorem transport {F:(x:α)→Form (Fin (n x))} (db:Matrix s n k F) (f:β→α) (old:Computes t (s∘f)):Matrix t (n∘f) k (fun x=>F (f x)):=by
  let Q:=fun y=>capacity (n (f y)) k
  exact lookup db (f∘Sigma.fst) ((source t Q).then_ (old.reindex Sigma.fst)) Sigma.snd (ordinal t Q)
theorem every {F:(x:α)→Form (Fin (n x))} (nv:N s n) (db:Matrix s n k F) (width:∀x,widthAtMost (F x) k)
    (p:(x:α)→Cl (Fin (n x))→Prop)
    (u:Test (key s (n:=fun x=>capacity (n x) k)) (fun z=>p z.1 (clause z.2))):Test s (fun x=>∀C∈F x,p x C):=by
  apply replace (everyRow (rank_ k nv) (imp db u));intro x;constructor
  · intro h C inF;obtain ⟨j,e⟩:=cover C (width x C inF);simpa only [e] using h j (e ▸ inF)
  · intro h j inF;exact h _ inF
theorem some_ {F:(x:α)→Form (Fin (n x))} (nv:N s n) (db:Matrix s n k F) (width:∀x,widthAtMost (F x) k)
    (p:(x:α)→Cl (Fin (n x))→Prop)
    (u:Test (key s (n:=fun x=>capacity (n x) k)) (fun z=>p z.1 (clause z.2))):Test s (fun x=>∃C∈F x,p x C):=by
  apply replace (someRow (rank_ k nv) (and_ db u));intro x;constructor
  · rintro ⟨j,h,v⟩;exact ⟨_,h,v⟩
  · rintro ⟨C,h,v⟩;obtain ⟨j,e⟩:=cover C (width x C h);exact ⟨j,e ▸ h,e ▸ v⟩
theorem count_ {F:(x:α)→Form (Fin (n x))} (nv:N s n) (db:Matrix s n k F) (width:∀x,widthAtMost (F x) k)
    (p:(x:α)→Cl (Fin (n x))→Prop) [∀x,DecidablePred (p x)]
    (u:Test (key s (n:=fun x=>capacity (n x) k)) (fun z=>p z.1 (clause z.2))):N s (fun x=>((F x).filter (p x)).card):=by
  have first:=leaders k nv
  apply (countRow (rank_ k nv) (and_ (and_ first db) u)).congr;intro x
  apply congrArg tally;apply Eq.trans _ (number (F x) (width x) (p x))
  apply congrArg Finset.card;ext j;simp only [Finset.mem_filter,Finset.mem_univ,true_and,yes,active]
theorem flipTwice {m:ℕ} (l:Lit (Fin m)):flip (flip l)=l:=by rcases l with ⟨v,b⟩;cases b <;>rfl
theorem flipCode {m:ℕ} (l:Lit (Fin m)):
    (names m (flip l)).val=(1-(names m l).val%2)+2*((names m l).val/2):=by
  rcases l with ⟨v,b⟩;cases b
  · change 1+2*v.val=1-(0+2*v.val)%2+2*((0+2*v.val)/2);omega
  · change 0+2*v.val=1-(1+2*v.val)%2+2*((1+2*v.val)/2);omega
theorem negated {C:(x:α)→Cl (Fin (n x))} (u:Reader s n C):
    Test (key s (n:=fun x=>n x*2)) (fun z=>flip ((names (n z.1)).symm z.2)∈C z.1):=by
  let L:=fun x=>n x*2;let row:=key s (n:=L);have ix:=ordinal s L
  have two:=const row 2
  have a:=plus (minus (const row 1) (rem_ ix two (fun _=>by decide))) (mul two (quot ix two (fun _=>by decide)))
  apply atLit u Sigma.fst (source s L)
  apply a.congr;intro z;dsimp only;rw [flipCode,Equiv.apply_symm_apply]
theorem taut_ {C:(x:α)→Cl (Fin (n x))} (nv:N s n) (u:Reader s n C):Test s (fun x=>taut (C x)):=by
  apply replace (someRow (mul nv (const s 2)) (and_ u (negated u)));intro x;constructor
  · rintro ⟨i,h,g⟩;exact ⟨_,h,g⟩
  · rintro ⟨l,h,g⟩;exact ⟨names _ l,by simpa only [Equiv.symm_apply_apply] using And.intro h g⟩
theorem kept {F:(x:α)→Form (Fin (n x))} (nv:N s n) (db:Matrix s n k F):Matrix s n k (fun x=>keep (F x)):=by
  have code:=column k nv
  exact replace (and_ db (not_ (taut_ (earlierN nv) code))) (fun _=>by simp only [MainSparse.keep,Finset.mem_filter])
theorem minimal_ {F:(x:α)→Form (Fin (n x))} (nv:N s n) (db:Matrix s n k F) (width:∀x,widthAtMost (F x) k):
    Matrix s n k (fun x=>minimal (F x)):=by
  let Q:=fun x=>capacity (n x) k;let row:=key s (n:=Q);let Q':=Q∘Sigma.fst (β:=fun x=>Fin (Q x))
  have r:=column k nv
  have left:=column k (earlierN (n:=Q) nv)
  have right:=lift r Sigma.fst (source row Q')
  have sub:=imp (subset_ (earlierN (earlierN nv)) left right) (subset_ (earlierN (earlierN nv)) right left)
  have quantified:=every (earlierN nv) (transport db Sigma.fst (source s Q)) (fun z=>width z.1)
    (fun z D=>D⊆clause z.2→clause z.2⊆D) sub
  exact replace (and_ db quantified) (fun _=>by simp only [MainSparse.minimal,Finset.mem_filter])
end Paper7.MainUniform.SparseBits
#print axioms Paper7.MainUniform.SparseBits.minimal_
#print axioms Paper7.MainUniform.SparseBits.count_
