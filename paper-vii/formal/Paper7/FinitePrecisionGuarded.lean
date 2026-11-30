import Paper7.FinitePrecisionRadius

/-! Branch-local division and data sections with a frozen prefix.
Legality is required only on the selected original inputs. The branch
predicate itself is produced by an actual low-digit observation. -/

namespace Paper7.FinitePrecision

variable {ι : Type} {side : ι → ℕ}

attribute [local instance] Classical.propDecidable

structure Region (side : ι → ℕ) where
  depth : ℕ
  holds : Box side → Prop
  frozen : ∀x y,Agree depth x y → (holds x↔holds y)

def fullRegion (side : ι → ℕ) : Region side := ⟨0,fun _=>True,fun _ _ _=>Iff.rfl⟩

def Scoped (r : Region side) (u w : ℕ) (f : Box side → Word w) : Prop :=
  ∃F,Local u w F ∧ ∀x,r.holds x → F x=f x

theorem scoped_raise {r : Region side} {u v w : ℕ} {f : Box side → Word w} (h : u≤v) (hf : Scoped r u w f) :
    Scoped r v w f := by
  obtain ⟨F,hF,e⟩ := hf;exact ⟨F,local_mono hF h,e⟩

private theorem constant_local (u w : ℕ) (c : Word w) : Local (side:=side) u w (fun _=>c) :=
  stable_local (fun _ _ _=>rfl)

private theorem protect {r : Region side} {u w : ℕ} {f : Box side → Word w} (hf : Scoped r u w f) (c : Word w) :
    ∃F,Local (max r.depth u) w F ∧ ∀x,F x=if r.holds x then f x else c := by
  classical
  obtain ⟨F,hF,he⟩ := hf
  let v := max r.depth u
  let Q (x : Box side) := if r.holds x then F x else c
  have hQ : Local v w Q := local_select (fun x y e=>r.frozen x y (agree_mono (le_max_left _ _) e))
    (local_mono hF (le_max_right _ _)) (constant_local _ _ c)
  exact ⟨Q,hQ,fun x=>by by_cases h : r.holds x <;> simp [Q,h,he x]⟩

private theorem scoped_inverse {r : Region side} {u w : ℕ} {f g : Box side → Word w}
    (hf : Scoped r u w f) (ok : ∀x,r.holds x → f x*g x=1) : Scoped r (max r.depth u) w g := by
  classical
  obtain ⟨F,hF,he⟩ := protect hf 1
  let G (x : Box side) := if r.holds x then g x else 1
  have hg (x) : F x*G x=1 := by by_cases h : r.holds x <;> simp [he,G,h,ok x]
  exact ⟨G,fun a n h=>(hF a n h).reciprocal (fun y=>hg (cellPoint _ a n h y)),fun x hx=>if_pos hx⟩

variable [Fintype ι] [DecidableEq ι]

private theorem scoped_shift {r : Region side} {u w a : ℕ} {f : Box side → Word (a+w)}
    (hf : Scoped r u (a+w) f) (ok : ∀x,r.holds x → 2^a∣(f x).val) :
    Scoped r (max r.depth u+Nat.log 2 (a+1)) w (fun x=>publicShift w a (f x)) := by
  classical
  obtain ⟨F,hF,he⟩ := protect hf 0
  have hleg (x) : 2^a∣(F x).val := by by_cases h : r.holds x <;> simp [he,h,ok x]
  exact ⟨_,local_public_shift hF hleg,fun x hx=>by rw [he,if_pos hx]⟩

inductive Register (side : ι → ℕ) : (r : Region side) → (u w : ℕ) → (Box side → Word w) → Prop where
  | input (r) (w : ℕ) (i : ι) : Register side r r.depth w (fun x=>(x i).val)
  | constant (r) (w : ℕ) (c : Word w) : Register side r r.depth w (fun _=>c)
  | carry {r r' : Region side} {u w f} (g : Register side r u w f) (sub : ∀x,r'.holds x → r.holds x) :
      Register side r' (max r'.depth u) w f
  | add {r u v w f g} : Register side r u w f → Register side r v w g → 
      Register side r (max r.depth (max u v)) w (fun x=>f x+g x)
  | sub {r u v w f g} : Register side r u w f → Register side r v w g → 
      Register side r (max r.depth (max u v)) w (fun x=>f x-g x)
  | mul {r u v w f g} : Register side r u w f → Register side r v w g → 
      Register side r (max r.depth (max u v)) w (fun x=>f x*g x)
  | reciprocal {r u w f g} : Register side r u w f → (∀x,r.holds x → f x*g x=1) → 
      Register side r (max r.depth u) w g
  | project {r u w v f} (h : v≤w) : Register side r u w f → 
      Register side r (max r.depth u) v (fun x=>narrow h (f x))
  | shift {r u w a f} : Register side r u (a+w) f → (∀x,r.holds x → 2^a∣(f x).val) → 
      Register side r (max r.depth u+Nat.log 2 (a+1)) w (fun x=>publicShift w a (f x))
  | sectionOf {r u c f} (w : ℕ) : Register side r u c f → 
      Register side r (max r.depth u+c) w (fun x=>EffectivePrecision.zeroExtend c w (f x))

theorem register_scoped {r : Region side} {u w : ℕ} {f : Box side → Word w}
    (g : Register side r u w f) : Scoped r u w f := by
  induction g with
  | input r w i => exact ⟨_,wordGate_local r.depth (.input w i),fun _ _=>rfl⟩
  | constant r w c => exact ⟨_,constant_local _ _ c,fun _ _=>rfl⟩
  | carry g sub ih =>
    obtain ⟨F,hF,e⟩ := ih
    exact ⟨F,local_mono hF (le_max_right _ _),fun x h=>e x (sub x h)⟩
  | @add r u v w f g a b ha hb | @sub r u v w f g a b ha hb | @mul r u v w f g a b ha hb =>
    obtain ⟨F,hF,ef⟩ := ha
    obtain ⟨G,hG,eg⟩ := hb
    have hf := local_mono hF ((le_max_left u v).trans (le_max_right r.depth _))
    have hg := local_mono hG ((le_max_right u v).trans (le_max_right r.depth _))
    first
    | exact ⟨_,fun c n h=>(hf c n h).add (hg c n h),fun x hx=>congrArg₂ (·+·) (ef x hx) (eg x hx)⟩
    | exact ⟨_,fun c n h=>(hf c n h).sub (hg c n h),fun x hx=>congrArg₂ (·-·) (ef x hx) (eg x hx)⟩
    | exact ⟨_,fun c n h=>(hf c n h).mul (hg c n h),fun x hx=>congrArg₂ (·*·) (ef x hx) (eg x hx)⟩
  | reciprocal _ ok ih => exact scoped_inverse ih ok
  | project h a ih =>
    obtain ⟨F,hF,ef⟩ := ih
    refine ⟨fun x=>narrow h (F x),?_,fun x hx=>congrArg _ (ef x hx)⟩
    exact fun c n hi=>(local_mono hF (le_max_right _ _) c n hi).project h
  | shift _ ok ih => exact scoped_shift ih ok
  | sectionOf w a ih =>
    obtain ⟨F,hF,ef⟩ := ih
    exact ⟨_,local_section (local_mono hF (le_max_right _ _)),fun x hx=>congrArg _ (ef x hx)⟩

theorem register_low {r : Region side} {u w k : ℕ} {f : Box side → Word w}
    (g : Register side r u w f) (hk : k≤w) (x y : Box side) (hx : r.holds x) (hy : r.holds y)
    (e : Agree (u+k) x y) : narrow hk (f x)=narrow hk (f y) := by
  obtain ⟨F,hF,ef⟩ := register_scoped g
  rw [←ef x hx,←ef y hy]
  exact local_low_stable hF hk x y e

variable {I A : Type} [Fintype I]

def Region.observe (r : Region side) (u w k : I → ℕ) (f : (i:I) → Box side → Word (w i))
    (g : ∀i,Register side r (u i) (w i) (f i)) (hk : ∀i,k i≤w i)
    (select : ((i:I) → Word (k i)) → A) (answer : A) : Region side where
  depth := max r.depth (Finset.univ.sup (fun i=>u i+k i))
  holds x := r.holds x ∧ select (fun i=>narrow (hk i) (f i x))=answer
  frozen x y e := by
    have hh := r.frozen x y (agree_mono (le_max_left _ _) e)
    have obs (hx : r.holds x) (hy : r.holds y) :
        (fun i=>narrow (hk i) (f i x))=(fun i=>narrow (hk i) (f i y)) := by
      funext i
      exact register_low (g i) (hk i) x y hx hy (agree_mono
        ((Finset.le_sup (f:=fun i=>u i+k i) (Finset.mem_univ i)).trans (le_max_right _ _)) e)
    exact ⟨fun ⟨hx,q⟩=>⟨hh.mp hx,(congrArg select (obs hx (hh.mp hx))).symm.trans q⟩,
      fun ⟨hy,q⟩=>⟨hh.mpr hy,(congrArg select (obs (hh.mpr hy) hy)).trans q⟩⟩

#print axioms register_scoped
#print axioms register_low
#print axioms Region.observe

end Paper7.FinitePrecision
