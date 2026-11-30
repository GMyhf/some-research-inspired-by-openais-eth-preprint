import Paper7.DNNFOriginalBridges

/-! Actual postorder addresses of every normalized node, with a
contiguous interval for every subtree occurrence. -/
noncomputable section
namespace Paper7.DNNF.OrdinaryTree.Binary
open Finset
open scoped Classical
variable {V:Type}

def Occ : Binary V→Type
  | .leaf _=>Unit
  | .pass _ q | .forget _ q=>Option q.Occ
  | .join _ p q=>Option (p.Occ⊕q.Occ)
def top : (t:Binary V)→t.Occ
  | .leaf _=>()
  | .pass _ _ | .forget _ _ | .join _ _ _=>none
def sub : (t:Binary V)→t.Occ→Binary V
  | .leaf b,_=>.leaf b
  | .pass b q,none=>.pass b q
  | .forget v q,none=>.forget v q
  | .join b p q,none=>.join b p q
  | .pass _ q,some i | .forget _ q,some i=>q.sub i
  | .join _ p _,some (.inl i)=>p.sub i
  | .join _ _ q,some (.inr i)=>q.sub i
def put : (t:Binary V)→(i:t.Occ)→(t.sub i).Occ→t.Occ
  | .leaf _,_,j=>j
  | .pass _ _,none,j=>j
  | .forget _ _,none,j=>j
  | .join _ _ _,none,j=>j
  | .pass _ q,some i,j=>some (q.put i j)
  | .forget _ q,some i,j=>some (q.put i j)
  | .join _ p _,some (.inl i),j=>some (.inl (p.put i j))
  | .join _ _ q,some (.inr i),j=>some (.inr (q.put i j))

theorem top_sub (t:Binary V) : t.sub t.top=t := by cases t <;> rfl

theorem put_sub (t:Binary V) (i:t.Occ) (j:(t.sub i).Occ) : t.sub (t.put i j)=(t.sub i).sub j := by
  induction t with
  | leaf=>rfl
  | pass b q ih=>cases i with | none=>rfl | some i=>exact ih i j
  | forget v q ih=>cases i with | none=>rfl | some i=>exact ih i j
  | join b p q hp hq=>rcases i with _|i|i;exact rfl;exact hp i j;exact hq i j

theorem put_top (t:Binary V) (i:t.Occ) : t.put i (t.sub i).top=i := by
  induction t with
  | leaf=>rfl
  | pass b q ih=>cases i with | none=>rfl | some i=>exact congrArg some (ih i)
  | forget v q ih=>cases i with | none=>rfl | some i=>exact congrArg some (ih i)
  | join b p q hp hq=>rcases i with _|i|i;exact rfl;exact congrArg (fun j=>some (Sum.inl j)) (hp i);exact congrArg (fun j=>some (Sum.inr j)) (hq i)

def code : (t:Binary V)→t.Occ→ℕ
  | .leaf _,_=>0
  | .pass _ q,none | .forget _ q,none=>q.size
  | .pass _ q,some i | .forget _ q,some i=>q.code i
  | .join _ p q,none=>p.size+q.size
  | .join _ p _,some (.inl i)=>p.code i
  | .join _ p q,some (.inr j)=>p.size+q.code j

theorem code_lt (t:Binary V) (i:t.Occ) : t.code i<t.size := by
  induction t with
  | leaf=>exact Nat.zero_lt_one
  | pass b q h=>cases i with | none=>exact Nat.lt_succ_self _ | some i=>exact Nat.lt_succ_of_lt (h i)
  | forget v q h=>cases i with | none=>exact Nat.lt_succ_self _ | some i=>exact Nat.lt_succ_of_lt (h i)
  | join b p q hp hq=>
    rcases i with _|i|j
    · exact Nat.lt_succ_self _
    · change p.code i<p.size+q.size+1;have h:=hp i;omega
    · change p.size+q.code j<p.size+q.size+1;have h:=hq j;omega

theorem code_top (t:Binary V) : t.code t.top+1=t.size := by cases t <;> rfl

theorem interval (t:Binary V) (i:t.Occ) : ∃k,∀ j,t.code (t.put i j)=k+(t.sub i).code j := by
  induction t with
  | leaf=>exact ⟨0,fun _=>rfl⟩
  | pass b q ih=>
    cases i with
    | none=>exact ⟨0,fun j=> (Nat.zero_add _).symm⟩
    | some i=>exact ih i
  | forget v q ih=>
    cases i with
    | none=>exact ⟨0,fun j=> (Nat.zero_add _).symm⟩
    | some i=>exact ih i
  | join b p q hp hq=>
    rcases i with _|i|j
    · exact ⟨0,fun _=>(Nat.zero_add _).symm⟩
    · exact hp i
    · obtain ⟨k,h⟩:=hq j
      exact ⟨p.size+k,fun a=>by change p.size+q.code (q.put j a)=(p.size+k)+(q.sub j).code a;rw [h,Nat.add_assoc]⟩

def number (t:Binary V) (i:t.Occ) : Fin t.size := ⟨t.code i,t.code_lt i⟩

theorem code_injective (t:Binary V) : Function.Injective t.code := by
  induction t with
  | leaf=>exact fun _ _ _=>rfl
  | pass b q ih=>
    rintro (_|i) (_|j) eq
    · rfl
    · exact False.elim ((q.code_lt j).ne eq.symm)
    · exact False.elim ((q.code_lt i).ne eq)
    · exact congrArg some (ih eq)
  | forget v q ih=>
    rintro (_|i) (_|j) eq
    · rfl
    · exact False.elim ((q.code_lt j).ne eq.symm)
    · exact False.elim ((q.code_lt i).ne eq)
    · exact congrArg some (ih eq)
  | join b p q hp hq=>
    rintro (_|i|i) (_|j|j) eq
    · rfl
    · have h:=p.code_lt j;change p.size+q.size=p.code j at eq;omega
    · have h:=q.code_lt j;change p.size+q.size=p.size+q.code j at eq;omega
    · have h:=p.code_lt i;change p.code i=p.size+q.size at eq;omega
    · exact congrArg (fun k=>some (Sum.inl k)) (hp eq)
    · have h:=p.code_lt i;change p.code i=p.size+q.code j at eq;omega
    · have h:=q.code_lt i;change p.size+q.code i=p.size+q.size at eq;omega
    · have h:=p.code_lt j;change p.size+q.code i=p.code j at eq;omega
    · exact congrArg (fun k=>some (Sum.inr k)) (hq (Nat.add_left_cancel eq))

theorem numbered (t:Binary V) : Function.Bijective t.number := by
  refine ⟨fun _ _ eq=>code_injective t (congrArg Fin.val eq),?_⟩
  intro n
  induction t with
  | leaf=>exact ⟨(),Fin.ext (by have:=n.isLt;change n.val<1 at this;change 0=n.val;omega)⟩
  | pass b q ih=>
    by_cases lt:n.val<q.size
    · obtain ⟨i,h⟩:=ih ⟨n.val,lt⟩;have eq:=congrArg Fin.val h;exact ⟨some i,Fin.ext eq⟩
    · exact ⟨none,Fin.ext (by have h:=n.isLt;change _<q.size+1 at h;change q.size=n.val;omega)⟩
  | forget v q ih=>
    by_cases lt:n.val<q.size
    · obtain ⟨i,h⟩:=ih ⟨n.val,lt⟩;have eq:=congrArg Fin.val h;exact ⟨some i,Fin.ext eq⟩
    · exact ⟨none,Fin.ext (by have h:=n.isLt;change _<q.size+1 at h;change q.size=n.val;omega)⟩
  | join b p q hp hq=>
    by_cases lt:n.val<p.size
    · obtain ⟨i,h⟩:=hp ⟨n.val,lt⟩;have eq:=congrArg Fin.val h;exact ⟨some (.inl i),Fin.ext eq⟩
    · by_cases mid:n.val<p.size+q.size
      · obtain ⟨j,h⟩:=hq ⟨n.val-p.size,by omega⟩
        refine ⟨some (.inr j),Fin.ext ?_⟩
        have eq:=congrArg Fin.val h;change q.code j=n.val-p.size at eq;change p.size+q.code j=n.val;omega
      · exact ⟨none,Fin.ext (by have h:=n.isLt;change _<p.size+q.size+1 at h;change p.size+q.size=n.val;omega)⟩

def index (t:Binary V) : t.Occ≃Fin t.size := Equiv.ofBijective t.number t.numbered

end Paper7.DNNF.OrdinaryTree.Binary
#print axioms Paper7.DNNF.OrdinaryTree.Binary.numbered
