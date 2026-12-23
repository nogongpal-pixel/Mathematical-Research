import MST87.Series
namespace MST87
noncomputable section
open PowerSeries

def PF (N d : ℕ) : PS := ∏ i ∈ Finset.range N, (1 + 3*X^(d*(i+1)))
end
end MST87
