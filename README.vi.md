# Ngân sách tác động điều khiển số chính xác (EDAB)

[English](README.md) · [Français](README.fr.md) · [Nederlands](README.nl.md) · **Tiếng Việt**

Kim Phuc Tran. *Exact digital actuation budgets and minimum command precision for robust control*.

1. Univ. Lille, ENSAIT, ULR 2461 – GEMTEX – Génie et Matériaux Textiles, F-59000 Lille, France
2. International Chair in Data Science and Explainable Artificial Intelligence, International Research Institute for Artificial Intelligence and Digital Transformation (IAD), Dong A University, 33 Xo Viet Nghe Tinh Street, Hoa Cuong Ward, Da Nang, Vietnam

## Bản thảo và chứng minh · R4

[Toàn văn](publication/dist/EDAB_Automatica_R4_Manuscript.pdf) · [LaTeX](publication/dist/EDAB_Automatica_R4_Source.zip) · [S1 · Mã và dữ liệu](publication/dist/EDAB_Automatica_R4_S1.zip) · [S2 · Chứng minh Lean](publication/dist/EDAB_Automatica_R4_S2.zip) · [Trọn bộ](publication/dist/EDAB_Automatica_R4_Package.zip)

Tám tệp Lean có 135 khai báo đã qua kiểm tra. Bảng đối chiếu chỉ rõ các khai báo tương ứng với 11 kết quả toán học và bốn ví dụ. Gói S1 cho phép chạy lại các phép so sánh số độc lập với Lean.

[Bảng đối chiếu](formal/README.md) · [Báo cáo Lean](publication/Lean_report.txt) · [Kết quả tính lại](publication/Numerical_report.txt)

## Tái lập nghiên cứu hiện tại

[Hướng dẫn tái lập](reproduction/README.md) trình bày phép kiểm tra 480 mô hình với mọi độ rộng cho phép và 305 trường hợp xét sự tồn tại của lưới nhị phân khi giữ cố định thông tin quan sát. Với 16 bit phần lẻ ở mỗi đầu mút quan sát, mô hình gốc cần tối thiểu 18 bit phần lẻ chung cho mỗi kênh điều khiển. Bộ giải cho phép các phần tử đường chéo tùy ý của ma trận trạng thái và tối ưu số bit cả khi có hoặc không có trần từng kênh. Bảng kết quả và thư mục kết quả bên dưới mô tả ba mô hình ban đầu.

    sh reproduction/reproduce.sh --no-plot

[Python API](edab/precision.py) · [CSV](reproduction/sweep.csv) · [JSON](reproduction/cross_check.json)


EDAB tính chính xác ngân sách chung tối thiểu cho hộp thông tin bất lợi nhất. Mô hình tuyến tính ghép có hệ số hữu tỷ, hệ số khuếch đại đầu vào dạng đường chéo và tác động trên lưới hữu hạn. Bước lưới trạng thái và điều khiển được chọn độc lập. Các lớp thặng dư giúp chỉ xét đại diện cực trị. Nếu khoảng lệnh của một kênh không chứa điểm lưới nào, tăng ngân sách vẫn không tạo được lệnh khả thi.

Nghiên cứu riêng về điều khiển liên tục · [exact-actuation-budgets](https://github.com/kimphuctran/exact-actuation-budgets).

## Bảng kết quả

Sau khi tải hoặc sao chép kho mã, mở [bảng kết quả](docs/results-dashboard.html) trong trình duyệt. Trang hoạt động ngoại tuyến. Chọn **Tiếng Việt** trong trình đơn ở đầu trang.

![Bảng kết quả](docs/images/interface.webp)

Kết quả chuẩn được tính chính xác bằng số hữu tỷ. Ngân sách số bị khuyết cho biết bài toán không khả thi do một hàng rỗng. Các ví dụ ba trạng thái và biên dương so sánh ứng viên theo lớp thặng dư với toàn bộ họ hình hộp cực đại.

## Tái lập kết quả

Dùng Python 3.10 trở lên tại thư mục gốc của kho. Thư viện chuẩn là đủ cho bộ giải, kiểm thử và thí nghiệm.

```bash
python -m unittest discover -s tests -v
python run_experiments.py
python verify_study.py
python -m edab examples/original.json --state-bits 16 --action-bits 16
python -m edab examples/positive_margin.json --state-bits 16 --action-bits 16
```

Tạo lại biểu đồ

```bash
python -m pip install matplotlib numpy
python docs/plot_resolution.py
```

[Bộ giải](edab/certify.py) · [Ví dụ](examples/) · [Kết quả](results/) · [Kiểm thử](tests/)

## Kết quả với bước lưới chung 2⁻¹⁶

| Trường hợp | Hộp thông tin cực đại | Ứng viên | Kết quả chính xác |
|---|---:|---:|---|
| Gốc | 14,689,126,320 | 900 | Hàng rỗng sau 101 lần kiểm tra |
| Biên dương | 14,689,126,320 | 900 | Ngân sách chung tối thiểu 19661/16384 |
| Ba trạng thái có nhiễu | 1,855,471,170,723,841 | 13,824 | Ngân sách chung tối thiểu 169985/131072 |

Trong 240 mô hình sinh với hạt giống 20261218, phép vét cạn độc lập xác nhận 107 trường hợp có ngân sách hữu hạn và 133 trường hợp không khả thi. Với 91 mô hình, việc liệt kê mọi độ rộng cũng cho cùng kết quả. Phép tính trực tiếp trên từng hàng xác nhận cả ba kết quả ở độ chính xác 16 bit. Với bước trạng thái 1/16 và ngân sách 1,25, trường hợp biên dương chọn (4,5) bit phần lẻ trong miền 0 đến 6 và cần ngân sách 39/32.

Mô hình giả định trạng thái thực vẫn nằm trong hộp quan sát khi lệnh có hiệu lực. Bộ giải trả về trạng thái chưa xác định nếu chạm giới hạn tính toán. Việc triển khai trên PLC cần kiểm tra riêng thời gian đáp ứng và sai số số học.
