import Paper7.AlgebraPermissionMenuWitness
import Paper7.AlgebraPermissionConditionalLayout

/-! Marginal certificates for actual menu entries. A MAIN entry uses its
own ordered-cell load. A D entry uses its own collision and active order. -/
namespace Paper7.PermissionMenuPhysical

open Finset CopyCuts TwoPrinted HeavyWords PhysicalCells SourceUnions CNFCloning OrdinaryPermissions
  PermissionMenuSchedule PermissionBundleFrame PermissionProbeTranscript PermissionPhysicalSecret
  PermissionAdaptiveWitness
open scoped Classical BigOperators

def Alphabet (A:Type) : Bool→Type
  | false => Fin 64
  | true => A
instance {A:Type} [Fintype A] (s:Bool) : Fintype (Alphabet A s) := by cases s <;> dsimp [Alphabet] <;> infer_instance
instance {A:Type} [DecidableEq A] (s:Bool) : DecidableEq (Alphabet A s) := by cases s <;> dsimp [Alphabet] <;> infer_instance
instance {A:Type} [Nonempty A] (s:Bool) : Nonempty (Alphabet A s) := by cases s <;> dsimp [Alphabet] <;> infer_instance

def width (u v:ℕ) : Bool→ℕ | false=>v | true=>u
def cost : Bool→ℕ | false=>37 | true=>19
variable {N u v:ℕ} {A:Type} {root:Fin N} {seed:Pins N→Bool}
  (g:Layouts u v A root seed)

noncomputable def word : (s:Bool)→Ports N→Word (width u v s) (Alphabet A s)
  | false=>appendixOwner g | true=>mainOwner g

variable [Fintype A] [DecidableEq A] [Nonempty A]

def Valid : Bool→Prop
  | false=>∃Δ,2*(cellCount v)^2*Δ≤wires root seed ∧ Collision g Δ
  | true=>MainLoad g ∧ 22≤Fintype.card A

theorem marginal (large:500000≤Nat.clog 2 N) (two:2≤N) (s:Bool) (valid:Valid g s) :
    cost s≤37 ∧ 1000*cost s≤891*Fintype.card (Alphabet A s) ∧
    ∀w,Fintype.card (Alphabet A s)^(width u v s+1)*size (word g s) w≤cost s*Fintype.card (Ports N) := by
  have bound:=PermissionConditionalLayout.strong root seed large two
  cases s with
  | false=>
    obtain ⟨Δ,room,coll⟩:=valid
    have act:=live_load g Δ room coll
    refine ⟨by decide,by change 1000*37≤891*64;decide,fun w=>?_⟩
    have full (w y:Word v (Fin 64)) : (Fintype.card (Word v (Fin 64)))^2*size (liveCell g) (w,y)≤2*wires root seed := by
      simpa only [Fintype.card_fun,Fintype.card_fin] using act w y
    have h:=CellOwnership.marginal (inWire root seed) (liveCell g) (appendixOwner g) (fun _=>rfl) _ full w
    have sz:wires root seed=lengthSum (Host root seed)*2 := by rw [wires,Fintype.card_prod,Fintype.card_bool,positions]
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,sz] at h
    change 64^(v+1)*size (appendixOwner g) w≤37*Fintype.card (Ports N)
    omega
  | true=>
    obtain ⟨load_,alphabet⟩:=valid
    refine ⟨by decide,?_,fun w=>?_⟩
    · change 1000*19≤891*Fintype.card A;omega
    · have full (w y:Word u A) : (Fintype.card (Word u A))^2*size (mainCell g) (w,y)≤2*lengthSum (Host root seed) := by
        simpa only [Fintype.card_fun,Fintype.card_fin] using load_ w y
      have h:=CellOwnership.marginal (inPos root seed) (mainCell g) (mainOwner g) (fun _=>rfl) _ full w
      rw [Fintype.card_fun,Fintype.card_fin] at h
      change Fintype.card A^(u+1)*size (mainOwner g) w≤19*Fintype.card (Ports N)
      omega

variable {O G:Type} [Fintype G] [Nonempty G] {B:O→G→Type}
  [∀o i,Fintype (B o i)] [∀o i,DecidableEq (B o i)] [∀o i,Nonempty (B o i)]
  (mu du:O→G→ℕ) (geom:(o:O)→(i:G)→Layouts (mu o i) (du o i) (B o i) root seed)
  (side:O→G→Bool) (q:O→ℕ)

theorem ordinary (large:40≤N) (logN:500000≤Nat.clog 2 N) (P:Program (Edge N) (printedK N) O)
    (reads:∀x,PermissionSecretThreshold.scale*(domain (inspect P blank x).1).card≤N*(N-1)*printedK N)
    (valid:∀x,let o:=(inspect P blank x).2;ready N (Fintype.card G) (q o) ∧
      ∀i,width (mu o i) (du o i) (side o i)+1≤q o ∧ Valid (geom o i) (side o i)) :
    ∃z:CycleCompletion.Spanning (Fin N),let hist:=online P blank (law (physical N) z)
      let o:=hist.2
      let w:=(fun i=>width (mu o i) (du o i) (side o i))
      let a:=(fun i=>Alphabet (B o i) (side o i))
      let sources:=(fun i=>word (geom o i) (side o i))
      ∀core:Finset (Fin N),1000*core.card≤N →
      ∃U:(i:G)→Fin (w i+1)→Finset (a i),
        Nonempty (Choice P hist root (PermissionMenuWords.cut w sources U)
          (fun i=>margin N (Fintype.card G) (w i.1+1))) ∧
        ∀i,N≤4000000000*Fintype.card G*margin N (Fintype.card G) (w i+1)*(w i+1).sqrt := by
  apply PermissionMenuWitness.ordinary (fun o i=>width (mu o i) (du o i) (side o i))
    (fun o i=>word (geom o i) (side o i)) (fun o i=>cost (side o i)) q root large P reads
  intro x
  let o:=(inspect P blank x).2
  obtain ⟨sched,local_⟩:=valid x
  refine ⟨sched,fun i=>⟨(local_ i).1,?_⟩⟩
  exact marginal (geom o i) logN (by omega) (side o i) (local_ i).2

#print axioms marginal
#print axioms ordinary
end Paper7.PermissionMenuPhysical
