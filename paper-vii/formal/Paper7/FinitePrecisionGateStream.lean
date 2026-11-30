import Paper7.FinitePrecisionStreamLists
import Paper7.FinitePrecisionAddressWriter
import Paper7.TruthCNF

/-! A direct final-index producer. A traversal of the already constructed
program emits the final gate clauses without repeatedly renaming old
clauses. Its offset register and every shifted port use binary ripple. -/

namespace Paper7.GateStream

open BitStream SharedCircuit DefinitionalCNF

variable {I V J : Type} {G:ℕ→Type}

def prependClause (addr:V→Tape→Tape) : Clause V→Tape→Tape
  | [],t=>false::t
  | (v,b)::l,t=>true::addr v (b::prependClause addr l t)

def chunks (addr:V→Tape→Tape) : CNF V→Tape→Tape
  | [],t=>t
  | c::F,t=>true::prependClause addr c (chunks addr F t)

theorem clause_written (a:Codec V) (c:Clause V) (t:Tape) :
    prependClause a.put c t=putList (a.pair .flag) c t := by
  induction c with
  | nil=>rfl
  | cons l c ih=>simp only [prependClause,putList,ih,Codec.pair,Codec.flag]

theorem chunks_end (a:Codec V) (F:CNF V) (t:Tape) :
    chunks a.put F (false::t)=(BitStream.formula a).put F t := by
  induction F with
  | nil=>rfl
  | cons c F ih=>change true::prependClause a.put c _=true::putList (a.pair .flag) c _
                 rw [clause_written,ih]; rfl

theorem chunks_app (f:V→Tape→Tape) (F L:CNF V) (t:Tape) :
    chunks f (F++L) t=chunks f F (chunks f L t) := by
  induction F with
  | nil=>rfl
  | cons c F ih=>simp [chunks,ih]

theorem clause_map (f:J→Tape→Tape) (v:V→J) (c:Clause V) (t:Tape) :
    prependClause f (c.map (fun p=>(v p.1,p.2))) t=prependClause (f ∘ v) c t := by
  induction c with
  | nil=>rfl
  | cons l c ih=>simp only [List.map_cons,prependClause,ih,Function.comp_apply]

theorem chunks_map (f:J→Tape→Tape) (v:V→J) (F:CNF V) (t:Tape) :
    chunks f (rename v F) t=chunks (f ∘ v) F t := by
  induction F with
  | nil=>rfl
  | cons c F ih=>change true::prependClause f _ (chunks f (rename v F) t)=_
                 rw [clause_map,ih];rfl

def whole (localRows : ∀ {k},G k→CNF (I⊕Fin (k+1))) : {n:ℕ}→Program G n→CNF (I⊕Fin n)
  | _,.empty=>[]
  | _,.push p g=>rename liftVar (whole localRows p)++localRows g

def place {n total:ℕ} (off:ℕ) (h:off+n≤total) : I⊕Fin n→I⊕Fin total :=
  Sum.map id (fun j=>⟨off+j.val,by have:=j.isLt;omega⟩)

def emitAddress (a:Codec I) (W:ℕ) (offset:Tape) {n:ℕ} : I⊕Fin n→Tape→Tape
  | .inl i,t=>false::a.put i t
  | .inr j,t=>true::ripple W offset (low W j.val []) false t

theorem addresses {n total:ℕ} (a:Codec I) (off:ℕ) (h:off+n≤total) :
    @emitAddress I a (addressWidth total) (low (addressWidth total) off []) n=
      (a.either (address total)).put ∘ place off h := by
  funext v t;rcases v with i|j
  · rfl
  · change true::ripple _ _ _ false t=true::low _ (off+j.val) t
    rw [ripple_low];rfl

structure Run where
  tape:Tape
  visits:ℕ
  clauses:ℕ
  literals:ℕ

def go (a:Codec I) (W:ℕ) (localRows:∀ {k},G k→CNF (I⊕Fin (k+1))) :
    {n:ℕ}→Program G n→Tape→Tape→Run
  | _,.empty,_,tail=>⟨tail,0,0,0⟩
  | _,.push p g,offset,tail=>
    let row:=localRows g
    let t:=chunks (emitAddress a W offset) row tail
    let result:=go a W localRows p (ripple W offset (low W 1 []) false []) t
    ⟨result.tape,result.visits+1,result.clauses+row.length,result.literals+(row.map List.length).sum⟩

theorem generated (a:Codec I) {total n:ℕ} (localRows:∀ {k},G k→CNF (I⊕Fin (k+1)))
    (p:Program G n) (off:ℕ) (h:off+n≤total) (tail:Tape) :
    (go a (addressWidth total) localRows p (low (addressWidth total) off []) tail).tape=
      chunks (a.either (address total)).put (rename (place off h) (whole localRows p)) tail := by
  induction p generalizing off tail with
  | empty=>rfl
  | @push k p g ih=>
    let W:=addressWidth total
    let v:=place (I:=I) (n:=k+1) off h
    have hk:off+1+k≤total:=by omega
    have step : v ∘ liftVar=place (I:=I) (n:=k) (off+1) hk := by
      funext x;rcases x with i|j
      · rfl
      · apply congrArg Sum.inr
        apply Fin.ext
        change off+(j.val+1)=off+1+j.val
        omega
    have old : rename v (rename liftVar (whole localRows p))=
        rename (place (off+1) hk) (whole localRows p) := by
      unfold rename
      simp only [List.map_map,Function.comp_def]
      apply List.map_congr_left
      intro c _
      apply List.map_congr_left
      intro l _
      exact congrArg (fun z=>(z,l.2)) (congrFun step l.1)
    change (go a W localRows p (ripple W (low W off []) (low W 1 []) false [])
      (chunks (emitAddress a W (low W off [])) (localRows g) tail)).tape=
      chunks _ (rename v (rename liftVar (whole localRows p)++localRows g)) tail
    rw [ripple_low]
    change (go a W localRows p (low W (off+1) []) _).tape=_
    rw [ih (off+1) hk]
    change chunks _ _ (chunks (emitAddress a (addressWidth total) _ ) _ _)=_
    rw [addresses a off h]
    have ap (P Q:CNF (I⊕Fin (k+1))) : rename v (P++Q)=rename v P++rename v Q:=List.map_append
    rw [ap,chunks_app,old,chunks_map _ v (localRows g)]

theorem traversal (a:Codec I) (W:ℕ) (localRows:∀ {k},G k→CNF (I⊕Fin (k+1)))
    {n:ℕ} (p:Program G n) (off tail:Tape) :
    let r:=go a W localRows p off tail
    r.visits=n ∧ r.clauses=(whole localRows p).length ∧
      r.literals=((whole localRows p).map List.length).sum := by
  induction p generalizing off tail with
  | empty=>exact ⟨rfl,rfl,rfl⟩
  | @push k p g ih=>
    let row:=localRows g
    let t:=chunks (emitAddress a W off) row tail
    obtain ⟨hv,hc,hl⟩:=ih (ripple W off (low W 1 []) false []) t
    dsimp only [t,row] at hv hc hl
    change _+1=k+1 ∧ _+row.length=(rename liftVar (whole localRows p)++row).length ∧
      _+(row.map List.length).sum=((rename liftVar (whole localRows p)++row).map List.length).sum
    simp only [hv,hc,hl,List.length_append,List.map_append,List.sum_append,rename,List.length_map,
      List.map_map,Function.comp_def]
    exact ⟨trivial,trivial,trivial⟩

theorem recovered (a:Codec I) (localRows:∀ {k},G k→CNF (I⊕Fin (k+1))) {n:ℕ}
    (p:Program G n) (out:Fin n) :
    let addr:=a.either (address n)
    let t:=chunks addr.put [[(.inr out,true)]] [false]
    let code:=(go a (addressWidth n) localRows p (low (addressWidth n) 0 []) t).tape
    (BitStream.formula addr).parse code=some (whole localRows p++[[(.inr out,true)]],[]) := by
  dsimp only
  rw [generated a localRows p 0 (by omega)]
  have idMap : place (I:=I) (n:=n) 0 (show 0+n≤n by omega)=id:=by
    funext v;rcases v with i|j
    · rfl
    · apply congrArg Sum.inr; apply Fin.ext; exact Nat.zero_add _
  rw [idMap]
  have idRows (L:CNF (I⊕Fin n)) : rename id L=L:=by simp [rename]
  rw [idRows,←chunks_app,chunks_end]
  exact (BitStream.formula _).parse_put _ []

#print axioms generated
#print axioms traversal
#print axioms recovered

end Paper7.GateStream
