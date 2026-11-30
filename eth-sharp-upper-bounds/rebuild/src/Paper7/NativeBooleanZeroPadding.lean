import Paper7.NativeBooleanBinaryCode

/-! The standard polynomial witness field has one representation for
each original input assignment. Its entire unused suffix is zero. -/
namespace Paper7.NativeBoolean.BinaryCode
open NativeBinary

def padded (n W : ℕ) (x : Fin n→Bool) (i : Fin W):=
  if h:i.val<n then x ⟨i.val,h⟩ else false
def tailZero (n : ℕ) (y : Fin W→Bool):Prop:=∀ i : Fin W, n ≤ i.val → y i=false
def restricted (fit : n≤W) (y : Fin W→Bool) : Fin n→Bool:=fun i=>y (Fin.castLE fit i)

theorem padded_tail (_fit : n≤W) (x : Fin n→Bool) : tailZero n (padded n W x):=by
  intro i hi
  simp [padded,show ¬i.val<n by omega]

theorem restricted_padded (fit : n≤W) (x : Fin n→Bool) : restricted fit (padded n W x)=x:=by
  funext i
  simp [restricted,padded,i.isLt]

theorem padded_restricted (fit : n≤W) (y : Fin W→Bool) (zeros : tailZero n y) :
    padded n W (restricted fit y)=y:=by
  funext i
  by_cases h:i.val<n
  · simp only [padded,dif_pos h,restricted]
    rfl
  · rw [padded,dif_neg h,zeros i (by omega)]

def paddingEquiv (fit : n≤W) : (Fin n→Bool) ≃ {y:Fin W→Bool // tailZero n y} where
  toFun x:=⟨padded n W x,padded_tail fit x⟩
  invFun y:=restricted fit y.val
  left_inv x:=restricted_padded fit x
  right_inv y:=Subtype.ext (padded_restricted fit y.val y.property)

theorem padded_memory (fit : n≤W) (x : Fin n→Bool) :
    memory (List.ofFn (padded n W x))=memory (List.ofFn x):=by
  funext z
  by_cases neg:z<0
  · rw [memory_blank _ z (Or.inl neg),memory_blank _ z (Or.inl neg)]
  · have pos : 0≤z:=by omega
    have back : (z.toNat:ℤ)=z:=Int.toNat_of_nonneg pos
    by_cases low:z.toNat<n
    · let i:Fin n:=⟨z.toNat,low⟩
      have l:=memory_at (List.ofFn (padded n W x)) ⟨z.toNat,by simp only [List.length_ofFn];omega⟩
      have r:=memory_at (List.ofFn x) ⟨z.toNat,by simpa only [List.length_ofFn] using low⟩
      rw [back] at l r
      rw [l,r]
      simp only [List.get_eq_getElem,List.getElem_ofFn,padded,dif_pos low]
    · rw [memory_blank (List.ofFn x) z (Or.inr (by simp only [List.length_ofFn];omega))]
      by_cases within:z.toNat<W
      · have l:=memory_at (List.ofFn (padded n W x)) ⟨z.toNat,by simpa only [List.length_ofFn] using within⟩
        rw [back] at l
        rw [l]
        simp only [List.get_eq_getElem,List.getElem_ofFn,padded,dif_neg low]
      · exact memory_blank _ z (Or.inr (by simp only [List.length_ofFn];omega))

theorem restricted_memory (fit : n≤W) (y : Fin W→Bool) (zeros : tailZero n y) :
    memory (List.ofFn y)=memory (List.ofFn (restricted fit y)):=by
  rw [←padded_memory fit (restricted fit y),padded_restricted fit y zeros]

#print axioms paddingEquiv
#print axioms restricted_memory
end Paper7.NativeBoolean.BinaryCode
