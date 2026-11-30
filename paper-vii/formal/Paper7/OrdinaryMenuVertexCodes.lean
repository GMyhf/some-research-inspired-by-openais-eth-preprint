import Paper7.OrdinaryMenuSlotSpins

/-! The two Boolean tags of the original row-number directory. Its final
range alternates the actual free and unit row of each added component. -/
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.Layout

theorem copyCode (n old j:ℕ) : [decide (j<n)]=[decide (byID n old j=Kind.copy)] := by
  by_cases initial:j<n
  · simp [byID,initial]
  · by_cases middle:j<old
    · simp [byID,initial,middle]
    · by_cases odd_:(j-old)%2=1
      · simp [byID,initial,middle,odd_]
      · simp [byID,initial,middle,odd_]

theorem clauseCode (n old j:ℕ) :
    (if decide (j<n)=true then [false] else if decide (j<old)=true then [true] else [decide ((j-old)%2=1)])=[decide (byID n old j=Kind.clause)] := by
  by_cases initial:j<n
  · simp [byID,initial]
  · by_cases middle:j<old
    · simp [byID,initial,middle]
    · by_cases odd_:(j-old)%2=1
      · simp [byID,initial,middle,odd_]
      · simp [byID,initial,middle,odd_]

#print axioms copyCode
#print axioms clauseCode
end Paper7.OrdinaryMenuPublic.LiteralFiles.Layout
