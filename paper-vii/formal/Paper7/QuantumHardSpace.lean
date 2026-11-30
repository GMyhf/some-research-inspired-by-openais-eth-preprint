import Paper7.QuantumCoinMachine

/-! A uniform hard space bound gives a finite set of actual reachable
configurations. Values outside the bounded work windows are derived from
the initial blank tapes and the physical write location in each step. -/
noncomputable section
namespace Paper7.QuantumCoinMachine
open QuantumFiniteAbsorption QuantumCoin
open scoped Classical
variable (m:Machine Q k) (x:Fin (L+2)→Fin 4) (out:Output n→Bool)
abbrev T:=table m x out
def Window (B:ℕ) (z:ℤ):Prop:= -(B:ℤ)≤z ∧ z≤B
def Hard (B:ℕ):Prop:=∀w q,run (T m x out) (.inr (start m L n)) w=.inr q→∀j,Window B (q.head j)
def blankOut (B:ℕ) (q:Config Q k L n):Prop:=∀j z,¬Window B z→q.tape j z=false
theorem clean (B:ℕ) (bound:Hard m x out B) (w:List Bool) (q:Config Q k L n)
    (actual:run (T m x out) (.inr (start m L n)) w=.inr q):blankOut B q:=by
  induction w using List.reverseRecOn generalizing q with
  | nil=>have eq:start m L n=q:=Sum.inr.inj actual;subst q;intro j z outside;rfl
  | append_singleton w b ih=>
    rw [upon] at actual
    cases before:run (T m x out) (.inr (start m L n)) w with
    | inl done=>rw [before] at actual;exact False.elim (Sum.noConfusion actual)
    | inr a=>
      rw [before] at actual;change (table m x out a b)=.inr q at actual
      unfold table at actual;split at actual
      · exact False.elim (Sum.noConfusion actual)
      · next op h=>
        have eq:=Sum.inr.inj actual;subst q;intro j z outside
        have ne:z≠a.head j:=fun e=>outside (e ▸ bound w a before j)
        rw [local_write _ _ _ _ ne];exact ih a before j z outside
def slot (B:ℕ) (z:Fin (2*B+1)):ℤ:=(z.val:ℤ)-B
theorem covers (B:ℕ) (z:ℤ) (inside:Window B z):∃i,slot B i=z:=by
  obtain ⟨lo,hi⟩:=inside;let a:ℕ:=(z+B).toNat
  have av:(a:ℤ)=z+B:=Int.toNat_of_nonneg (by omega)
  have small:a<2*B+1:=by omega
  exact ⟨⟨a,small⟩,by change (a:ℤ)-B=z;omega⟩
def position (B:ℕ) (z:ℤ):Fin (2*B+1):=⟨min (z+B).toNat (2*B),by omega⟩
theorem restores (B:ℕ) (z:ℤ) (h:Window B z):slot B (position B z)=z:=by
  obtain ⟨l,r⟩:=h;have eq:((z+B).toNat:ℤ)=z+B:=Int.toNat_of_nonneg (by omega)
  change ((min (z+B).toNat (2*B):ℕ):ℤ)-B=z;rw [Nat.min_eq_left (by omega)];omega
abbrev Code (Q:Type) (k L n B:ℕ):=Q×Fin (L+2)×(Fin k→Fin (2*B+1))×(Fin k→Fin (2*B+1)→Bool)×Fin (n+1)×(Fin n→Bool)
def encode (B:ℕ) (q:Config Q k L n):Code Q k L n B:=
  (q.control,q.inputHead,fun j=>position B (q.head j),fun j i=>q.tape j (slot B i),q.out.cursor,q.out.bits)
theorem inj (B:ℕ) (bound:Hard m x out B):
    Function.Injective (fun q:Reached (T m x out) (start m L n)=>encode B q.val):=by
  rintro ⟨q,st⟩ ⟨r,rt⟩ eq;obtain ⟨ws,sw⟩:=st;obtain ⟨wt,tw⟩:=rt
  change encode B q=encode B r at eq
  simp only [encode,Prod.mk.injEq] at eq
  obtain ⟨ctrl,inp,head_,tape_,cursor,bits⟩:=eq
  apply Subtype.ext
  have he:q.head=r.head:=by
    funext j;rw [←restores B (q.head j) (bound _ _ sw j),←restores B (r.head j) (bound _ _ tw j)]
    exact congrArg (slot B) (congrFun head_ j)
  have te:q.tape=r.tape:=by
    funext j z;by_cases h:Window B z
    · obtain ⟨i,eq⟩:=covers B z h;rw [←eq];exact congrFun (congrFun tape_ j) i
    · exact (clean m x out B bound ws q sw j z h).trans (clean m x out B bound wt r tw j z h).symm
  cases q with | mk q0 q1 q2 q3 qo=>cases r with | mk r0 r1 r2 r3 ro=>
    cases qo;cases ro;dsimp only at *;congr
theorem irrational_barrier [Fintype Q] (B:ℕ) (hard:Hard m x out B)
    (done:prob (T m x out) (fun _=>true) (.inr (start m L n))=1):
    prob (T m x out) id (.inr (start m L n))≠Complex.normSq (QuantumSegments.standard QuantumHTH.gates false false):=by
  let A:=T m x out;let s:=start m L n;letI:Finite (Reached A s):=Finite.of_injective _ (inj m x out B hard)
  letI:Fintype (Reached A s):=Fintype.ofFinite _
  obtain ⟨v,h⟩:=QuantumCoin.rational (restricted A s) (real_live A s done)
  intro eq
  exact QuantumHTH.irrational ⟨v (initial A s),((probability_ A s id (.inr (initial A s))).symm.trans (h _)).symm.trans eq⟩
#print axioms irrational_barrier
end Paper7.QuantumCoinMachine
end
