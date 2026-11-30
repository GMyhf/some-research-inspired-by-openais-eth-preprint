import RetainedFrameCallback
import CanonicalSerialMap

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open Paper7.ReductionLanguages (PolyBound)
open SharpUpper.Canonical (pair_length)
open SharpUpper.Canonical.Loop (computes_trajectory)

def Retained.at {α : Type} {β : α → Type}
    (emit : (a : α) → β a → List Bool) (p : Σ a, List (β a)) (i : Nat) :
    Retained α β :=
  ⟨p.1,p.2.drop i,(p.2.take i).flatMap (emit p.1)⟩

theorem retained_advances {α : Type} {β : α → Type}
    (emit : (a : α) → β a → List Bool) (p : Σ a, List (β a)) (i : Nat) :
    (Retained.at emit p i).next emit = Retained.at emit p (i+1) := by
  have dr : p.2.drop (i+1)=(p.2.drop i).tail := by rw [←List.drop_drop]; simp
  have pr := prefix_flatMap (emit p.1) p.2 i
  unfold Retained.next Retained.at
  rw [dr,pr]
  cases e : p.2.drop i with
  | nil => simp
  | cons b bs => simp

private theorem plen (x y : List Bool) : (pair x y).length=2*x.length+1+y.length :=
  pair_length _ _

private theorem list_le_bank (enc : α → List Bool) (xs : List α) :
    xs.length ≤ (serialInput enc xs).length := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    simp only [serialInput,List.map_cons,rowBank_cons,plen,List.length_cons] at ih ⊢
    omega

theorem actual_retained_map {α : Type} {β : α → Type}
    (ctx : α → List Bool) (enc emit : (a : α) → β a → List Bool)
    (default : (a : α) → β a)
    (defaultBytes : Prints ctx (fun a=>enc a (default a)))
    (run : Computes (fun p : Σ a, β a=>pair (ctx p.1) (enc p.1 p.2))
      (fun p=>emit p.1 p.2)) :
    Computes (fun p : Σ a, List (β a)=>pair (ctx p.1) (serialInput (enc p.1) p.2))
      (fun p=>p.2.flatMap (emit p.1)) := by
  let Job := Σ a, List (β a)
  let src : Job → List Bool := fun p=>pair (ctx p.1) (serialInput (enc p.1) p.2)
  let n (p : Job) := p.2.length+1
  let tr (p : Job) (i : Nat) := (Retained.at emit p i).file ctx enc
  let S (p : Job) := (tr p 0).length
  obtain ⟨A,d,cost⟩ := run.size_bound
  have poly : PolyBound (fun z=>4*z+4+z*(A*(3*z+2)^d)) := by
    repeat' first | exact PolyBound.identity | apply PolyBound.constant |
      apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨C,e,pc⟩ := poly
  have start : Prints src (fun p=>tr p 0) := by
    let w := copy src
    exact w.first.both (w.second.both (constant src []))
  have layout (p : Job) :
      S p = 2*(ctx p.1).length+1+(2*(serialInput (enc p.1) p.2).length+1) := by
    simp [S,tr,Retained.at,Retained.file,plen]
  have card (p : Job) : p.2.length ≤ S p := by
    have q := list_le_bank (enc p.1) p.2
    rw [layout]
    omega
  have stages (p : Job) (j : Nat) :
      (tr p j).length ≤ 4*S p+4+S p*(A*(3*S p+2)^d) := by
    have dx : (ctx p.1).length ≤ S p := by rw [layout]; omega
    have dy : (serialInput (enc p.1) p.2).length ≤ S p := by rw [layout]; omega
    have sz : ∀ b ∈ p.2.take j, (emit p.1 b).length ≤ A*(3*S p+2)^d := by
      intro b hb
      have q := (payload_le_bank (enc p.1) p.2 b (List.mem_of_mem_take hb)).trans dy
      have v := cost ⟨p.1,b⟩
      have h : (pair (ctx p.1) (enc p.1 b)).length+1 ≤ 3*S p+2 := by rw [plen]; omega
      exact v.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))
    have acc := flatMagnitude (emit p.1) (p.2.take j) _ sz
    have count : (p.2.take j).length ≤ S p := (by simp : (p.2.take j).length ≤ p.2.length) |>.trans (card p)
    have u := acc.trans (Nat.mul_le_mul_right (A*(3*S p+2)^d) count)
    have tail_ := (frameSuffix_le (enc p.1) p.2 j).trans dy
    simp only [tr,Retained.at,Retained.file,plen]
    omega
  have callback : Computes (fun p : Σ a : Job, Fin (n a)=>false::tr p.1 p.2.val)
      (fun p=>decide (p.2.val+1=n p.1)::tr p.1 (p.2.val+1)) := by
    apply ((retained_callback ctx enc emit default defaultBytes run).reindex
      (fun p : Σ a : Job, Fin (n a)=>Retained.at emit p.1 p.2.val)).congr
    intro p
    change (p.1.2.drop p.2.val).isEmpty ::
      ((Retained.at emit p.1 p.2.val).next emit).file ctx enc = _
    rw [retained_advances]
    have b := p.2.isLt
    suffices h : (p.1.2.drop p.2.val).isEmpty=decide (p.2.val+1=n p.1) by
      exact congrArg₂ List.cons h rfl
    dsimp [n] at b ⊢
    cases z : p.1.2.drop p.2.val with
    | nil =>
      have h := congrArg List.length z
      simp [List.length_drop] at h
      simp [show p.2.val=p.1.2.length by omega]
    | cons a as =>
      have h := congrArg List.length z
      simp [List.length_drop] at h
      simp [show p.2.val≠p.1.2.length by omega]
  have go := @computes_trajectory Job n tr (fun _=>Nat.zero_lt_succ _) C e
    (by
      intro p
      have q := card p
      have l : p.2.length+1 ≤ 4*S p+4+S p*(A*(3*S p+2)^d) := by omega
      exact l.trans (pc (S p)))
    (fun p j _=>(stages p j).trans (pc (S p))) callback
  have finish : Prints (fun p=>tr p (n p)) (fun p=>p.2.flatMap (emit p.1)) := by
    let source := copy (fun p : Job=>tr p (n p))
    apply source.second.second.congr
    intro p
    change (p.2.take (p.2.length+1)).flatMap (emit p.1) = _
    rw [List.take_of_length_le (by omega)]
  exact start.computes.then_ (go.then_ finish.computes)

#print axioms retained_advances
#print axioms actual_retained_map
end SharpETH.GeneralSender.ClauseBank
