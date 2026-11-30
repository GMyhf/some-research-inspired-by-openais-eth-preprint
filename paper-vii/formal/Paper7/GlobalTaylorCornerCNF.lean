import Paper7.GlobalEdgeHardPins
import Mathlib.Data.Fintype.Card

/-! A literal ordinary CNF for an original graph corner. The old verifier
inputs are physically pinned by unit clauses. Each of the hd independent
witness bits occurs twice in a binary equality with its determined copy. -/
noncomputable section
namespace Paper7.GlobalTaylor.CornerCNF
open DefinitionalCNF GlobalEdge GlobalEdge.HardPins
open scoped Classical
variable {J:Type} [Fintype J]
abbrev Old (m w:ℕ):=Input m w⊕Fin (built m w).length
abbrev Var (m w k:ℕ):=Old m w⊕(Fin k×Bool)
def pins {S:Type} [Fintype S] (x:S→Bool):CNF S:=Finset.univ.toList.map (fun i=>[(i,x i)])
def screen (u:J→Bool):CNF Empty:=Finset.univ.toList.flatMap (fun j=>if u j then [] else [[]])
def pair {k:ℕ} (i:Fin k):CNF (Fin k×Bool):=
    [[((i,false),false),((i,true),true)],[((i,false),true),((i,true),false)]]
def copies (k:ℕ):CNF (Fin k×Bool):=(List.finRange k).flatMap pair
def file {m w:ℕ} (k:ℕ) (x:Half (E:=Fin m) (2^w)) (u:J→Bool):CNF (Var m w k):=
    rename Sum.inl (gateCNF m w)++rename (fun i=>Sum.inl (Sum.inl i)) (pins (digits x))++
      rename (fun e:Empty=>e.elim) (screen u)++rename Sum.inr (copies k)

theorem holds_pins {S:Type} [Fintype S] (x z:S→Bool):Holds (pins x) z↔z=x:=by
  constructor
  · intro h;funext i;have q:=h [(i,x i)] (List.mem_map.mpr ⟨i,Finset.mem_toList.mpr (Finset.mem_univ i),rfl⟩)
    cases a:x i <;>cases b:z i <;>simp_all [clauseValue,literalValue]
  · rintro rfl l hl;obtain ⟨i,_,rfl⟩:=List.mem_map.mp hl;cases h:z i <;>simp [clauseValue,literalValue,h]

theorem holds_screen (u:J→Bool) (z:Empty→Bool):Holds (screen u) z↔∀j,u j=true:=by
  constructor
  · intro holds j;by_contra ne_;have mem:[]∈screen u:=List.mem_flatMap.mpr ⟨j,Finset.mem_toList.mpr (Finset.mem_univ j),by simp [ne_]⟩
    exact Bool.false_ne_true (holds [] mem)
  · intro h l hl;obtain ⟨j,_,no⟩:=List.mem_flatMap.mp hl;simp [h j] at no

theorem holds_pair {k:ℕ} (i:Fin k) (z:(Fin k×Bool)→Bool):Holds (pair i) z↔z (i,false)=z (i,true):=by
  simp only [pair,Holds,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,clauseValue,List.any_cons,List.any_nil,literalValue]
  cases z (i,false) <;>cases z (i,true) <;>decide

theorem holds_copies (k:ℕ) (z:(Fin k×Bool)→Bool):Holds (copies k) z↔∀i,z (i,false)=z (i,true):=by
  constructor
  · intro h i;apply (holds_pair i z).mp;intro l hl;exact h l (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,hl⟩)
  · intro h l hl;obtain ⟨i,_,mem⟩:=List.mem_flatMap.mp hl;exact (holds_pair i z).mpr (h i) l mem

def pack {m w k:ℕ} (x:Half (E:=Fin m) (2^w)) (f:Fin k→Bool):Var m w k→Bool:=
  Sum.elim (Sum.elim (digits x) ((gateProgram m w).run (TruthCNF.Gate.value (digits x)))) (fun ib=>f ib.1)

theorem models {m w k:ℕ} (x:Half (E:=Fin m) (2^w)) (u:J→Bool) (z:Var m w k→Bool):
    Holds (file k x u) z↔consistent (2^w) x ∧ (∀j,u j=true) ∧ z=pack x (fun i=>z (.inr (i,false))):=by
  simp only [file,holds_append,holds_rename,holds_pins,holds_screen,holds_copies]
  let aux:=fun i:Fin (built m w).length=>z (.inl (.inr i))
  constructor
  · rintro ⟨⟨⟨old,pinned⟩,live⟩,paired⟩
    have split:z ∘ Sum.inl=Sum.elim (digits x) aux:=by funext i;cases i with | inl i=>exact congrFun pinned i | inr i=>rfl
    rw [split] at old;obtain ⟨built_,consistent_⟩:=(hard_pin_extension x aux).mp old
    refine ⟨consistent_,live,?_⟩;funext y;rcases y with (i|i)|⟨i,t⟩
    · exact congrFun pinned i
    · exact congrFun built_ i
    · cases t with | false=>rfl | true=>exact (paired i).symm
  · rintro ⟨con,live,eq_⟩
    have old:Holds (gateCNF m w) (z ∘ Sum.inl):=by
      have s:z ∘ Sum.inl=Sum.elim (digits x) ((gateProgram m w).run (TruthCNF.Gate.value (digits x))):=by
        funext i;exact congrFun eq_ (.inl i)
      rw [s];exact (hard_pin_extension x _).mpr ⟨rfl,con⟩
    refine ⟨⟨⟨old,funext (fun i=>congrFun eq_ (.inl (.inl i)))⟩,live⟩,?_⟩
    intro i;exact (congrFun eq_ (.inr (i,true))).symm

theorem ordinary_count {m w:ℕ} (h:ℕ) (x:Half (E:=Fin m) (2^w)) (u:J→Bool):
    let k:=h*Fintype.card J
    Fintype.card {z:Var m w k→Bool // Holds (file k x u) z}=
      if consistent (2^w) x ∧ (∀j,u j=true) then 2^k else 0:=by
  let k:=h*Fintype.card J;dsimp only
  by_cases ok:consistent (2^w) x ∧ (∀j,u j=true)
  · rw [if_pos ok]
    let equiv:{z:Var m w k→Bool // Holds (file k x u) z}≃(Fin k→Bool):={
      toFun:=fun z i=>z.val (.inr (i,false))
      invFun:=fun f=>⟨pack x f,(models x u _).mpr ⟨ok.1,ok.2,rfl⟩⟩
      left_inv:=fun z=>Subtype.ext ((models x u z.val).mp z.property).2.2.symm
      right_inv:=fun _=>rfl}
    rw [Fintype.card_congr equiv];simp [k]
  · rw [if_neg ok];apply Fintype.card_eq_zero_iff.mpr
    exact ⟨fun z=>let a:=(models x u _).mp z.property;ok ⟨a.1,a.2.1⟩⟩

end Paper7.GlobalTaylor.CornerCNF
#print axioms Paper7.GlobalTaylor.CornerCNF.ordinary_count
